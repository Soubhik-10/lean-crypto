//! Polynomial arithmetic and sampling for FIPS 204.

#[cfg(all(
    feature = "shared-shake",
    any(test, not(all(target_arch = "x86_64", target_feature = "sse2")))
))]
use lean_shake::Shake128;
#[cfg(feature = "shared-shake")]
use lean_shake::Shake256;
#[cfg(all(
    not(feature = "shared-shake"),
    any(test, not(all(target_arch = "x86_64", target_feature = "sse2")))
))]
use shake::Shake128;
#[cfg(not(feature = "shared-shake"))]
use shake::Shake256;
use shake::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, Zeroizing};

pub(crate) const N: usize = 256;
pub(crate) const Q: i32 = 8_380_417;

/// A polynomial or its NTT image. Both use residues in [0, Q).
#[derive(Clone)]
pub(crate) struct Poly(pub(crate) [i32; N]);

impl Zeroize for Poly {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// Convert a signed value in (-Q, Q) to its canonical residue.
#[inline]
pub(crate) const fn canonical(x: i32) -> i32 {
    x + ((x >> 31) & Q)
}

/// Convert a residue in [0, Q) to the centered representative.
#[inline]
pub(crate) const fn center(x: i32) -> i32 {
    x - (!((x - (Q / 2 + 1)) >> 31) & Q)
}

#[inline]
const fn add_mod(a: i32, b: i32) -> i32 {
    canonical(a + b - Q)
}

#[cfg(target_pointer_width = "64")]
#[inline]
const fn mul_mod(a: i32, b: i32) -> i32 {
    // For a*b < 2^46, this reciprocal underestimates the quotient by at
    // most one. The difference is in [0, 2Q), so one subtraction suffices.
    const RECIP: u128 = (1 << 46) / Q as u128;
    let product = a as u64 * b as u64;
    let quotient = ((product as u128 * RECIP) >> 46) as u64;
    canonical((product - quotient * Q as u64) as i32 - Q)
}

// Use the low-word multiplier on embedded targets. RV32I has no integer
// multiply instruction, so avoid a software routine with early termination.
#[inline]
const fn multiply_short(a: u32, b: u32) -> u32 {
    if cfg!(all(target_arch = "riscv32", not(target_feature = "m"))) {
        let mut sum = 0;
        let mut bit = 0;
        while bit < 12 {
            let mask = 0u32.wrapping_sub((a >> bit) & 1);
            sum += (b << bit) & mask;
            bit += 1;
        }
        sum
    } else {
        a * b
    }
}

#[cfg(not(target_pointer_width = "64"))]
#[inline]
const fn mul_mod(a: i32, b: i32) -> i32 {
    // Each factor is below 2^23. Multiplying their 12-bit parts avoids
    // operand-dependent wide-multiply instructions on some 32-bit cores.
    let (a, b) = (a as u32, b as u32);
    let (a_lo, a_hi) = (a & 0xfff, a >> 12);
    let (b_lo, b_hi) = (b & 0xfff, b >> 12);
    let low = multiply_short(a_lo, b_lo);
    let mid = multiply_short(a_lo, b_hi) + multiply_short(a_hi, b_lo);
    let high = multiply_short(a_hi, b_hi);
    let x = low as u64 + ((mid as u64) << 12) + ((high as u64) << 24);

    // Replace each 2^23 by 2^13-1 modulo Q. Starting below 2^46, the
    // first two folds give values below 2^36 and 2^27 respectively.
    // The third is strictly below 2Q.
    const fn fold(x: u64) -> u64 {
        let high = x >> 23;
        (x & ((1 << 23) - 1)) + (high << 13) - high
    }
    canonical(fold(fold(fold(x))) as i32 - Q)
}

/// Divide a value in [0, 2^24) by 2*gamma2 for either parameter set.
/// Both the reciprocal and estimated quotient fit within 12 bits.
#[inline]
pub(crate) const fn div_rem<const GAMMA2: i32>(x: i32) -> (i32, i32) {
    let modulus = 2 * GAMMA2;
    let reciprocal = const { (1u32 << 24) / (2 * GAMMA2) as u32 };
    let quotient = (multiply_short(reciprocal, x as u32) >> 24) as i32;
    let remainder = x - multiply_short(quotient as u32, modulus as u32) as i32;
    // The floor reciprocal gives a quotient exact or one below the true one.
    let reduce = !((remainder - modulus) >> 31);
    (quotient + (reduce & 1), remainder - (reduce & modulus))
}

#[derive(Clone, Copy)]
struct Twiddle {
    value: i32,
    #[cfg(target_pointer_width = "64")]
    reciprocal: u32,
}

impl Twiddle {
    const fn new(value: i32) -> Self {
        Self {
            value,
            #[cfg(target_pointer_width = "64")]
            reciprocal: (((value as u64) << 32) / Q as u64) as u32,
        }
    }

    #[inline]
    const fn multiply(self, x: i32) -> i32 {
        #[cfg(target_pointer_width = "64")]
        {
            // The reciprocal is floor(value * 2^32 / Q). Since x < Q,
            // the estimated quotient is exact or one below the true one.
            let q = ((x as u64 * self.reciprocal as u64) >> 32) as u32;
            let remainder = (x as u32)
                .wrapping_mul(self.value as u32)
                .wrapping_sub(q.wrapping_mul(Q as u32));
            canonical(remainder as i32 - Q)
        }
        #[cfg(not(target_pointer_width = "64"))]
        {
            mul_mod(self.value, x)
        }
    }
}

const ZETAS: [Twiddle; N] = {
    let mut zetas = [Twiddle::new(0); N];
    let mut power = 1;
    let mut k = 0;
    while k < N {
        zetas[(k as u8).reverse_bits() as usize] = Twiddle::new(power);
        power = ((power as i64 * 1753) % Q as i64) as i32;
        k += 1;
    }
    zetas
};

impl Poly {
    pub(crate) const ZERO: Self = Self([0; N]);

    #[inline(always)]
    fn ntt_layer<const HALF: usize>(&mut self) {
        let start = N / (2 * HALF);
        for (i, block) in self.0.chunks_exact_mut(2 * HALF).enumerate() {
            let (lo, hi) = block.split_at_mut(HALF);
            let zeta = ZETAS[start + i];
            for (a, b) in lo.iter_mut().zip(hi) {
                let t = zeta.multiply(*b);
                *b = canonical(*a - t);
                *a = add_mod(*a, t);
            }
        }
    }

    /// FIPS 204 Algorithm 41, in-place.
    pub(crate) fn ntt(&mut self) {
        self.ntt_layer::<128>();
        self.ntt_layer::<64>();
        self.ntt_layer::<32>();
        self.ntt_layer::<16>();
        self.ntt_layer::<8>();
        self.ntt_layer::<4>();
        self.ntt_layer::<2>();
        self.ntt_layer::<1>();
    }

    #[inline(always)]
    fn intt_layer<const HALF: usize>(&mut self) {
        let end = N / HALF - 1;
        for (i, block) in self.0.chunks_exact_mut(2 * HALF).enumerate() {
            let (lo, hi) = block.split_at_mut(HALF);
            let zeta = ZETAS[end - i];
            for (a, b) in lo.iter_mut().zip(hi) {
                let t = *a;
                *a = add_mod(t, *b);
                *b = zeta.multiply(canonical(*b - t));
            }
        }
    }

    /// FIPS 204 Algorithm 42, in-place.
    pub(crate) fn intt(&mut self) {
        self.intt_layer::<1>();
        self.intt_layer::<2>();
        self.intt_layer::<4>();
        self.intt_layer::<8>();
        self.intt_layer::<16>();
        self.intt_layer::<32>();
        self.intt_layer::<64>();
        // The final inverse layer uses ZETAS[1] for its only butterfly group.
        // Fold the inverse-length scale into that twiddle to save one multiply
        // per pair and a separate pass over all the coefficients.
        const INV_N: i32 = 8_347_681;
        const SCALE: Twiddle = Twiddle::new(INV_N);
        const SCALE_ZETA: Twiddle =
            Twiddle::new(((INV_N as i64 * ZETAS[1].value as i64) % Q as i64) as i32);
        let (lo, hi) = self.0.split_at_mut(N / 2);
        for (a, b) in lo.iter_mut().zip(hi) {
            let t = *a;
            *a = SCALE.multiply(add_mod(t, *b));
            *b = SCALE_ZETA.multiply(canonical(*b - t));
        }
    }

    pub(crate) fn pointwise(&self, rhs: &Self) -> Self {
        Self(core::array::from_fn(|i| mul_mod(self.0[i], rhs.0[i])))
    }

    pub(crate) fn add_pointwise(&mut self, a: &Self, b: &Self) {
        for (dst, (&a, &b)) in self.0.iter_mut().zip(a.0.iter().zip(&b.0)) {
            *dst = add_mod(*dst, mul_mod(a, b));
        }
    }

    pub(crate) fn add(&mut self, rhs: &Self) {
        for (out, &x) in self.0.iter_mut().zip(&rhs.0) {
            *out = add_mod(*out, x);
        }
    }

    pub(crate) fn sub(&mut self, rhs: &Self) {
        for (out, &x) in self.0.iter_mut().zip(&rhs.0) {
            *out = canonical(*out - x);
        }
    }

    /// FIPS 204 Algorithms 30 and 32. The matrix coefficients are sampled
    /// directly in the NTT domain. The seed, row and column are public.
    #[cfg(any(test, not(all(target_arch = "x86_64", target_feature = "sse2"))))]
    pub(crate) fn uniform(rho: &[u8; 32], row: u8, col: u8) -> Self {
        let mut xof = Shake128::default();
        xof.update(rho);
        xof.update(&[col, row]);
        let mut reader = xof.finalize_xof();
        let mut poly = Self::ZERO;
        let mut j = 0;
        let mut block = [0; 168];
        loop {
            reader.read(&mut block);
            for &[lo, mid, hi] in block.as_chunks::<3>().0 {
                let x = i32::from_le_bytes([lo, mid, hi & 0x7f, 0]);
                if x < Q {
                    poly.0[j] = x;
                    j += 1;
                    if j == N {
                        return poly;
                    }
                }
            }
        }
    }

    /// FIPS 204 Algorithms 15 and 31. Key generation uses eta 2 or 4.
    pub(crate) fn sample_eta(seed: &[u8; 64], nonce: u16, eta: i32) -> Self {
        let mut reader = seeded_xof(seed, nonce);
        let mut poly = Self::ZERO;
        let mut j = 0;
        let mut block = Zeroizing::new([0; 136]);
        let limit = if eta == 2 { 15 } else { 9 };
        loop {
            reader.read(&mut block[..]);
            for &byte in &*block {
                for x in [byte & 15, byte >> 4] {
                    if x < limit {
                        let x = i32::from(x);
                        let c = if eta == 2 {
                            // Reduce a nibble below 15 without division.
                            x - (!((x - 5) >> 31) & 5) - (!((x - 10) >> 31) & 5)
                        } else {
                            x
                        };
                        poly.0[j] = canonical(eta - c);
                        j += 1;
                        if j == N {
                            return poly;
                        }
                    }
                }
            }
        }
    }

    /// FIPS 204 Algorithm 34 for one polynomial at the specified nonce.
    pub(crate) fn sample_mask(seed: &[u8; 64], nonce: u16, gamma1: i32) -> Self {
        let mut packed = Zeroizing::new([0; 640]);
        let bytes = &mut packed[..32 * (gamma1.ilog2() as usize + 1)];
        seeded_xof(seed, nonce).read(bytes);
        let mut poly = Self::ZERO;
        let mut words = Zeroizing::new([0i32; 4]);
        if gamma1 == 1 << 17 {
            for (src, dst) in bytes
                .as_chunks::<9>()
                .0
                .iter()
                .zip(poly.0.chunks_exact_mut(4))
            {
                for i in 0..4 {
                    let p = 2 * i;
                    words[i] = i32::from_le_bytes([src[p], src[p + 1], src[p + 2], 0]);
                    dst[i] = canonical(gamma1 - ((words[i] >> (2 * i)) & 0x3ffff));
                }
            }
        } else {
            assert_eq!(gamma1, 1 << 19);
            for (&[a, b, c, d, e], dst) in bytes
                .as_chunks::<5>()
                .0
                .iter()
                .zip(poly.0.chunks_exact_mut(2))
            {
                words[0] = i32::from_le_bytes([a, b, c, 0]);
                words[1] = i32::from_le_bytes([c, d, e, 0]);
                dst[0] = canonical(gamma1 - (words[0] & 0xfffff));
                dst[1] = canonical(gamma1 - (words[1] >> 4));
            }
        }
        poly
    }

    /// FIPS 204 Algorithm 29. The challenge seed is part of the signature.
    pub(crate) fn challenge(seed: &[u8], tau: usize) -> Self {
        let mut xof = Shake256::default();
        xof.update(seed);
        let mut reader = xof.finalize_xof();
        let mut signs = [0; 8];
        reader.read(&mut signs);
        let mut signs = u64::from_le_bytes(signs);
        let mut poly = Self::ZERO;
        let mut byte = [0];
        for i in (N - tau)..N {
            reader.read(&mut byte);
            while usize::from(byte[0]) > i {
                reader.read(&mut byte);
            }
            let j = usize::from(byte[0]);
            poly.0[i] = poly.0[j];
            poly.0[j] = canonical(1 - 2 * (signs as i32 & 1));
            signs >>= 1;
        }
        poly
    }
}

fn seeded_xof(seed: &[u8; 64], nonce: u16) -> impl XofReader {
    let mut xof = Shake256::default();
    xof.update(seed);
    xof.update(&nonce.to_le_bytes());
    xof.finalize_xof()
}

// Retain the bit-stream decoder as an independent control for the grouped sampler.
#[cfg(test)]
mod mask_costs {
    use super::*;

    fn reference(seed: &[u8; 64], nonce: u16, gamma1: i32) -> Poly {
        let mut packed = Zeroizing::new([0; 640]);
        let bits = gamma1.ilog2() + 1;
        let mask = (1u32 << bits) - 1;
        let bytes = &mut packed[..32 * bits as usize];
        seeded_xof(seed, nonce).read(bytes);
        let mut bytes = bytes.iter();
        let mut poly = Poly::ZERO;
        let mut pending = Zeroizing::new(0u32);
        let mut count = 0;
        for coefficient in &mut poly.0 {
            while count < bits {
                *pending |= u32::from(*bytes.next().expect("fixed mask width")) << count;
                count += 8;
            }
            *coefficient = canonical(gamma1 - (*pending & mask) as i32);
            *pending >>= bits;
            count -= bits;
        }
        poly
    }

    #[test]
    fn grouped_matches_signing_sampler() {
        for gamma in [1 << 17, 1 << 19] {
            for nonce in [0, 1, 4, 255, 256, 1023, u16::MAX] {
                let seed = core::array::from_fn(|i| (nonce as u8).wrapping_add(i as u8));
                assert_eq!(
                    reference(&seed, nonce, gamma).0,
                    Poly::sample_mask(&seed, nonce, gamma).0
                );
            }
        }
    }

    #[test]
    #[ignore = "release benchmark"]
    fn mask_and_transform() {
        extern crate std;
        use core::hint::black_box;
        use std::time::Instant;

        // Each sample covers 256 attempts' worth of masks, with and without the forward NTT.
        for (gamma, width) in [(1 << 17, 4u16), (1 << 19, 5)] {
            for transform in [false, true] {
                let mut times = [[0; 2]; 9];
                for (round, pair) in times.iter_mut().enumerate() {
                    for i in [round % 2, 1 - round % 2] {
                        let sample = [reference, Poly::sample_mask][i];
                        let seed = black_box([round as u8; 64]);
                        let start = Instant::now();
                        for nonce in 0..256 * width {
                            let mut poly = Zeroizing::new(sample(&seed, nonce, gamma));
                            if transform {
                                poly.ntt();
                            }
                            black_box(&*poly);
                        }
                        pair[i] = start.elapsed().as_nanos() / 256;
                    }
                }
                for (i, name) in ["reference", "grouped"].into_iter().enumerate() {
                    let mut values = times.map(|pair| pair[i]);
                    values.sort_unstable();
                    std::println!(
                        "{width} masks {name} ntt={transform} median {} ns [{}..{}]",
                        values[4],
                        values[0],
                        values[8]
                    );
                }
            }
        }
    }
}

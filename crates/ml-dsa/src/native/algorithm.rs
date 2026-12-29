//! FIPS 204 algorithms 6–8, with cached matrix and key transforms.

use super::polynomial::{N, Poly, Q, canonical, center, div_rem};
use super::{EncodedKey, Error, MlDsaParams, SigningKey, VerifyingKey};
use core::array;
#[cfg(feature = "shared-shake")]
use lean_shake::Shake256;
#[cfg(not(feature = "shared-shake"))]
use shake::Shake256;
use shake::{ExtendableOutput, Update, XofReader};
use zeroize::{Zeroize, Zeroizing};

const D: u32 = 13;

const T1_BYTES: usize = N * 10 / 8;

#[derive(Clone, Copy)]
pub(super) struct Params {
    pub eta: i32,
    pub tau: usize,
    pub beta: i32,
    pub gamma1: i32,
    pub omega: usize,
    pub challenge_len: usize,
}

pub(super) const ML44: Params = Params {
    eta: 2,
    tau: 39,
    beta: 78,
    gamma1: 1 << 17,
    omega: 80,
    challenge_len: 32,
};
pub(super) const ML65: Params = Params {
    eta: 4,
    tau: 49,
    beta: 196,
    gamma1: 1 << 19,
    omega: 55,
    challenge_len: 48,
};

type Matrix<const K: usize, const L: usize> = [[Poly; L]; K];

#[derive(Clone)]
#[allow(
    unnameable_types,
    missing_debug_implementations,
    reason = "sealed parameter storage"
)]
pub struct Public<const K: usize, const L: usize> {
    matrix: Matrix<K, L>,
    t1_ntt: [Poly; K],
    tr: [u8; 64],
}

struct SecretMaterial<const K: usize, const L: usize> {
    k: [u8; 32],
    s1_ntt: [Poly; L],
    s2_ntt: [Poly; K],
    t0_ntt: [Poly; K],
}

impl<const K: usize, const L: usize> Zeroize for SecretMaterial<K, L> {
    fn zeroize(&mut self) {
        self.k.zeroize();
        self.s1_ntt.zeroize();
        self.s2_ntt.zeroize();
        self.t0_ntt.zeroize();
    }
}

#[allow(
    unnameable_types,
    missing_debug_implementations,
    reason = "sealed parameter storage"
)]
pub struct Secret<const K: usize, const L: usize, const PK: usize> {
    secret: Zeroizing<SecretMaterial<K, L>>,
}

fn xof(output: &mut [u8], inputs: &[&[u8]]) {
    let mut state = Shake256::default();
    for part in inputs {
        state.update(part);
    }
    state.finalize_xof().read(output);
}

fn message_hash(tr: &[u8; 64], message: &[u8], context: &[u8], len: u8) -> [u8; 64] {
    let mut mu = [0; 64];
    xof(&mut mu, &[tr, &[0, len], context, message]);
    mu
}

#[cfg_attr(all(target_arch = "x86_64", target_feature = "sse2"), inline(always))]
fn matrix<const K: usize, const L: usize>(rho: &[u8; 32]) -> Matrix<K, L> {
    #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
    {
        let mut matrix = [const { [const { Poly::ZERO }; L] }; K];
        super::matrix_batch::expand(rho, &mut matrix);
        matrix
    }
    #[cfg(not(all(target_arch = "x86_64", target_feature = "sse2")))]
    {
        array::from_fn(|row| array::from_fn(|col| Poly::uniform(rho, row as u8, col as u8)))
    }
}

fn row_product<const L: usize>(row: &[Poly; L], ntt: &[Poly; L]) -> Poly {
    let mut result = Poly::ZERO;
    for (a, b) in row.iter().zip(ntt) {
        result.add_pointwise(a, b);
    }
    result
}

fn verification_product<const L: usize>(
    row: &[Poly; L],
    response: &[Poly; L],
    challenge: &Poly,
    public: &Poly,
) -> Poly {
    #[cfg(target_pointer_width = "64")]
    {
        // Every operand comes from the public key or signature. With L <= 5,
        // the positive offset keeps the sum below 6*q^2 and prevents underflow.
        const { assert!(L <= 5) };
        Poly(array::from_fn(|i| {
            let sum = row
                .iter()
                .zip(response)
                .fold(Q as u64 * Q as u64, |sum, (a, b)| {
                    sum + a.0[i] as u64 * b.0[i] as u64
                });
            let sum = sum - challenge.0[i] as u64 * public.0[i] as u64;
            const RECIPROCAL: u128 = (1u128 << 64) / Q as u128;
            let quotient = ((u128::from(sum) * RECIPROCAL) >> 64) as u64;
            canonical((sum - quotient * Q as u64) as i32 - Q)
        }))
    }
    #[cfg(not(target_pointer_width = "64"))]
    {
        let mut result = row_product(row, response);
        result.sub(&challenge.pointwise(public));
        result
    }
}

/// FIPS 204 BitPack and SimpleBitPack use the same little-endian bit order.
/// Callback results must fit in the requested public width.
fn pack(dst: &mut [u8], bits: usize, mut coefficient: impl FnMut(usize) -> u32) {
    fn group<const BITS: usize, const COEFFICIENTS: usize, const BYTES: usize>(
        dst: &mut [u8],
        coefficient: &mut impl FnMut(usize) -> u32,
    ) {
        for (group, bytes) in dst.chunks_exact_mut(BYTES).enumerate() {
            let mut value = 0u128;
            for i in 0..COEFFICIENTS {
                value |= u128::from(coefficient(group * COEFFICIENTS + i)) << (i * BITS);
            }
            bytes.copy_from_slice(&value.to_le_bytes()[..BYTES]);
        }
    }
    match bits {
        4 => group::<4, 2, 1>(dst, &mut coefficient),
        6 => group::<6, 4, 3>(dst, &mut coefficient),
        10 => group::<10, 4, 5>(dst, &mut coefficient),
        18 => group::<18, 4, 9>(dst, &mut coefficient),
        20 => group::<20, 2, 5>(dst, &mut coefficient),
        _ => unreachable!("fixed encoding width"),
    }
}

/// Iterate over one fixed-width encoded polynomial without allocation.
fn unpack(src: &[u8], bits: usize, mut coefficient: impl FnMut(usize, i32)) {
    fn group<const BITS: usize, const COEFFICIENTS: usize, const BYTES: usize>(
        src: &[u8],
        coefficient: &mut impl FnMut(usize, i32),
    ) {
        for (group, bytes) in src.chunks_exact(BYTES).enumerate() {
            let mut encoded = [0; 16];
            encoded[..BYTES].copy_from_slice(bytes);
            let value = u128::from_le_bytes(encoded);
            for i in 0..COEFFICIENTS {
                coefficient(
                    group * COEFFICIENTS + i,
                    ((value >> (i * BITS)) & ((1 << BITS) - 1)) as i32,
                );
            }
        }
    }
    match bits {
        4 => group::<4, 2, 1>(src, &mut coefficient),
        6 => group::<6, 4, 3>(src, &mut coefficient),
        10 => group::<10, 4, 5>(src, &mut coefficient),
        18 => group::<18, 4, 9>(src, &mut coefficient),
        20 => group::<20, 2, 5>(src, &mut coefficient),
        _ => unreachable!("fixed encoding width"),
    }
}

impl<const K: usize, const L: usize> Public<K, L> {
    /// Algorithms 22–23. Every fixed-width public key encoding is valid.
    pub(super) fn from_bytes(encoded: &[u8]) -> Self {
        let rho = encoded[..32].try_into().expect("fixed public key width");
        let mut t1_ntt = [const { Poly::ZERO }; K];
        for (poly, bytes) in t1_ntt.iter_mut().zip(encoded[32..].chunks_exact(T1_BYTES)) {
            unpack(bytes, 10, |i, value| poly.0[i] = value << D);
            poly.ntt();
        }
        let mut tr = [0; 64];
        xof(&mut tr, &[encoded]);
        Self {
            matrix: matrix(rho),
            t1_ntt,
            tr,
        }
    }

    /// Algorithm 8, accepting only canonical encodings from Algorithm 27.
    pub(super) fn verify<const GAMMA2: i32>(
        &self,
        params: Params,
        message: &[u8],
        context: &[u8],
        signature: &[u8],
    ) -> bool {
        let Ok(len) = u8::try_from(context.len()) else {
            return false;
        };
        let z_bits = params.gamma1.ilog2() as usize + 1;
        let z_width = N * z_bits / 8;
        if signature.len() != params.challenge_len + L * z_width + params.omega + K {
            return false;
        }
        let (challenge_bytes, rest) = signature.split_at(params.challenge_len);
        let (z_bytes, packed_hint) = rest.split_at(L * z_width);
        let (hint_positions, hint_counts) = packed_hint.split_at(params.omega);
        // Reject noncanonical public hints before transforming the response.
        let mut start = 0;
        for count in hint_counts {
            let end = usize::from(*count);
            if end < start || end > params.omega {
                return false;
            }
            if !hint_positions[start..end]
                .windows(2)
                .all(|pair| pair[0] < pair[1])
            {
                return false;
            }
            start = end;
        }
        if !hint_positions[start..].iter().all(|&value| value == 0) {
            return false;
        }

        let mut z_ntt = [const { Poly::ZERO }; L];
        for (poly, bytes) in z_ntt.iter_mut().zip(z_bytes.chunks_exact(z_width)) {
            let mut norm = 0;
            unpack(bytes, z_bits, |i, value| {
                let z = params.gamma1 - value;
                norm = norm.max(z.abs());
                poly.0[i] = canonical(z);
            });
            if norm >= params.gamma1 - params.beta {
                return false;
            }
            poly.ntt();
        }

        let mu = message_hash(&self.tr, message, context, len);
        let mut digest = Shake256::default();
        digest.update(&mu);
        let mut c_ntt = Poly::challenge(challenge_bytes, params.tau);
        c_ntt.ntt();
        let mut start = 0;
        let mut packed = [0; N * 6 / 8];
        let w1_bits = w1_bits::<GAMMA2>();
        let packed = &mut packed[..N * w1_bits / 8];
        for (i, row) in self.matrix.iter().enumerate() {
            let mut approx = verification_product(row, &z_ntt, &c_ntt, &self.t1_ntt[i]);
            approx.intt();
            let end = usize::from(hint_counts[i]);
            let modulus = (Q - 1) / (2 * GAMMA2);
            let mut high: [u8; N] = array::from_fn(|j| decompose::<GAMMA2>(approx.0[j]).0 as u8);
            for &position in &hint_positions[start..end] {
                let index = usize::from(position);
                let (value, low) = decompose::<GAMMA2>(approx.0[index]);
                high[index] = if low > 0 {
                    ((value + 1) % modulus) as u8
                } else {
                    ((value + modulus - 1) % modulus) as u8
                };
            }
            pack(packed, w1_bits, |j| u32::from(high[j]));
            digest.update(packed);
            start = end;
        }
        let mut expected = [0; 48];
        let expected = &mut expected[..params.challenge_len];
        digest.finalize_xof().read(expected);
        expected == challenge_bytes
    }
}

impl<const K: usize, const L: usize, const PK: usize> Secret<K, L, PK> {
    /// Algorithm 6. Split H(seed || k || l, 128) into rho, rho_prime and K.
    pub(super) fn from_seed<P>(seed: &[u8; 32], eta: i32) -> SigningKey<P>
    where
        P: MlDsaParams<Secret = Self, Public = Public<K, L>>,
        EncodedKey<P>: From<[u8; PK]>,
    {
        let mut expanded = Zeroizing::new([0u8; 128]);
        xof(&mut expanded[..], &[seed, &[K as u8, L as u8]]);
        let (rho, rest) = expanded.split_at(32);
        let (rho_prime, k) = rest.split_at(64);
        let rho_prime = rho_prime.try_into().expect("64-byte sampling seed");
        let mut secret = Zeroizing::new(SecretMaterial {
            k: k.try_into().expect("32-byte signing seed"),
            s1_ntt: array::from_fn(|i| Poly::sample_eta(rho_prime, i as u16, eta)),
            s2_ntt: array::from_fn(|i| Poly::sample_eta(rho_prime, (L + i) as u16, eta)),
            t0_ntt: [const { Poly::ZERO }; K],
        });
        for poly in &mut secret.s1_ntt {
            poly.ntt();
        }

        // Fill the prepared key in place to avoid copying the expanded matrix.
        let mut public = VerifyingKey::<P> {
            key: Public {
                matrix: matrix(rho.try_into().expect("32-byte matrix seed")),
                t1_ntt: [const { Poly::ZERO }; K],
                tr: [0; 64],
            },
            encoded: [0; PK].into(),
        };
        let Public { matrix, t1_ntt, tr } = &mut public.key;
        public.encoded[..32].copy_from_slice(rho);
        for (i, (row, bytes)) in matrix
            .iter()
            .zip(public.encoded[32..].chunks_exact_mut(T1_BYTES))
            .enumerate()
        {
            let mut t = Zeroizing::new(row_product(row, &secret.s1_ntt));
            t.intt();
            t.add(&secret.s2_ntt[i]);
            pack(bytes, 10, |j| {
                let high = (t.0[j] + (1 << (D - 1)) - 1) >> D;
                let scaled = high << D;
                t1_ntt[i].0[j] = scaled;
                secret.t0_ntt[i].0[j] = canonical(t.0[j] - scaled);
                high as u32
            });
            t1_ntt[i].ntt();
            secret.t0_ntt[i].ntt();
            secret.s2_ntt[i].ntt();
        }
        xof(tr, &[&public.encoded]);
        SigningKey {
            secret: Self { secret },
            public,
        }
    }

    /// Algorithm 7. Each attempt reserves L consecutive, distinct 16-bit nonces.
    pub(super) fn sign<const GAMMA2: i32>(
        &self,
        params: Params,
        public: &Public<K, L>,
        message: &[u8],
        context: &[u8],
        random: &[u8; 32],
        signature: &mut [u8],
    ) -> Result<(), Error> {
        let len = u8::try_from(context.len()).map_err(|_| Error::new())?;
        let mu = message_hash(&public.tr, message, context, len);
        let mut mask_seed = Zeroizing::new([0; 64]);
        xof(&mut mask_seed[..], &[&self.secret.k, random, &mu]);
        let (challenge_bytes, rest) = signature.split_at_mut(params.challenge_len);
        let z_bits = params.gamma1.ilog2() as usize + 1;
        let z_width = N * z_bits / 8;
        let (z_bytes, packed_hint) = rest.split_at_mut(L * z_width);
        let (hint_positions, hint_counts) = packed_hint.split_at_mut(params.omega);
        let w1_bits = w1_bits::<GAMMA2>();

        for nonce in (0..=usize::from(u16::MAX) + 1 - L).step_by(L) {
            let mut z: Zeroizing<[Poly; L]> = Zeroizing::new(array::from_fn(|i| {
                Poly::sample_mask(&mask_seed, (nonce + i) as u16, params.gamma1)
            }));
            let mut w: Zeroizing<[Poly; K]> = {
                // Accumulate one column at a time so only one transformed mask
                // polynomial is live. Each row still sums in column order.
                let mut w = Zeroizing::new([const { Poly::ZERO }; K]);
                let mut y_ntt = Zeroizing::new(Poly::ZERO);
                for (j, y) in z.iter().enumerate() {
                    y_ntt.0.copy_from_slice(&y.0);
                    y_ntt.ntt();
                    for (poly, row) in w.iter_mut().zip(&public.matrix) {
                        poly.add_pointwise(&row[j], &y_ntt);
                    }
                }
                for poly in &mut *w {
                    poly.intt();
                }
                w
            };
            let mut digest = Shake256::default();
            digest.update(&mu);
            let mut packed = Zeroizing::new([0; N * 6 / 8]);
            let packed = &mut packed[..N * w1_bits / 8];
            for poly in w.iter() {
                pack(packed, w1_bits, |i| decompose::<GAMMA2>(poly.0[i]).0 as u32);
                digest.update(packed);
            }
            let mut trial_challenge = Zeroizing::new([0; 48]);
            let trial_challenge = &mut trial_challenge[..params.challenge_len];
            digest.finalize_xof().read(trial_challenge);
            let mut c_ntt = Zeroizing::new(Poly::challenge(trial_challenge, params.tau));
            c_ntt.ntt();

            // Accumulate whole-vector bounds before making a rejection decision.
            let mut invalid = 0u32;
            for (poly, secret) in z.iter_mut().zip(&self.secret.s1_ntt) {
                let mut cs = Zeroizing::new(c_ntt.pointwise(secret));
                cs.intt();
                poly.add(&cs);
                for &value in &poly.0 {
                    invalid |= u32::from(center(value).abs() >= params.gamma1 - params.beta);
                }
            }
            for (poly, secret) in w.iter_mut().zip(&self.secret.s2_ntt) {
                let mut cs = Zeroizing::new(c_ntt.pointwise(secret));
                cs.intt();
                poly.sub(&cs);
                for &value in &poly.0 {
                    invalid |=
                        u32::from(decompose::<GAMMA2>(value).1.abs() >= GAMMA2 - params.beta);
                }
            }
            if invalid != 0 {
                continue;
            }

            let mut hints = Zeroizing::new([[0u8; N]; K]);
            let mut weight = 0;
            for (i, (poly, secret)) in w.iter().zip(&self.secret.t0_ntt).enumerate() {
                let mut ct0 = Zeroizing::new(c_ntt.pointwise(secret));
                ct0.intt();
                for ((hint, &value), &delta) in hints[i].iter_mut().zip(&poly.0).zip(&ct0.0) {
                    invalid |= u32::from(center(delta).abs() >= GAMMA2);
                    let original = decompose::<GAMMA2>(value).0;
                    let adjusted = decompose::<GAMMA2>(canonical(value + delta - Q)).0;
                    *hint = u8::from(original != adjusted);
                    weight += usize::from(*hint);
                }
            }
            if invalid != 0 || weight > params.omega {
                continue;
            }

            for (poly, bytes) in z.iter().zip(z_bytes.chunks_exact_mut(z_width)) {
                pack(bytes, z_bits, |i| {
                    (params.gamma1 - center(poly.0[i])) as u32
                });
            }
            challenge_bytes.copy_from_slice(trial_challenge);
            // At this point the accepted hint is public.
            let mut written = 0;
            for (row, count) in hints.iter().zip(hint_counts.iter_mut()) {
                for (index, bit) in row.iter().enumerate() {
                    if *bit != 0 {
                        hint_positions[written] = index as u8;
                        written += 1;
                    }
                }
                *count = written as u8;
            }
            hint_positions[written..].fill(0);
            return Ok(());
        }
        Err(Error::new())
    }
}

const fn w1_bits<const GAMMA2: i32>() -> usize {
    ((Q - 1) / (2 * GAMMA2) - 1).ilog2() as usize + 1
}

/// Algorithm 36. Input is in [0, q). The top interval wraps to high bits
/// zero and its signed low part is one smaller because q ≡ 1 mod 2γ₂.
#[inline]
fn decompose<const GAMMA2: i32>(value: i32) -> (i32, i32) {
    let (high, remainder) = div_rem::<GAMMA2>(value + GAMMA2 - 1);
    let low = remainder - (GAMMA2 - 1);
    let wrap = i32::from(high == (Q - 1) / (2 * GAMMA2));
    (high & (wrap - 1), low - wrap)
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn verification_product_matches_reduced_products() {
        for offset in [0, 1, Q / 2, Q - 1] {
            let row: [_; 5] = array::from_fn(|j| {
                Poly(array::from_fn(|i| {
                    ((i * 1709 + j * 907) as i32 + offset) % Q
                }))
            });
            let z: [_; 5] = array::from_fn(|j| {
                Poly(array::from_fn(|i| {
                    Q - 1 - ((i * 1009 + j * 131) as i32 + offset) % Q
                }))
            });
            let challenge = Poly([offset; N]);
            let public = Poly([Q - 1; N]);
            let mut expected = row_product(&row, &z);
            expected.sub(&challenge.pointwise(&public));
            assert_eq!(
                verification_product(&row, &z, &challenge, &public).0,
                expected.0
            );
        }
    }

    // All rows use the same public key and the same empty-context, 32-byte workload.
    #[test]
    #[ignore = "release benchmark"]
    fn verification_costs() {
        extern crate std;
        use crate::{MlDsa44, MlDsa65};
        use core::hint::black_box;
        use std::{println, time::Instant};

        fn measure<T>(label: &str, mut f: impl FnMut() -> T) {
            let mut samples = [0; 7];
            black_box(f());
            for sample in &mut samples {
                let start = Instant::now();
                for _ in 0..256 {
                    black_box(f());
                }
                *sample = start.elapsed().as_nanos() / 256;
            }
            samples.sort_unstable();
            println!(
                "{label} median {} ns [{}..{}]",
                samples[3], samples[0], samples[6]
            );
        }

        fn profile<P: MlDsaParams<Public = Public<K, L>>, const K: usize, const L: usize>() {
            let signing = SigningKey::<P>::from_seed(&[7; 32]);
            let encoded = signing.verifying_key_ref().as_ref();
            let key = VerifyingKey::<P>::try_from(encoded).unwrap();
            let rho: &[u8; 32] = encoded[..32].try_into().unwrap();
            let msg = [0xa5; 32];
            let sig = signing.sign_with_context(&msg, &[]).unwrap();
            assert!(key.verify_with_context(&msg, &[], &sig));
            assert!(!key.verify_with_context(&[0; 32], &[], &sig));

            println!(
                "ML-DSA-{K}{L}, prepared key {} bytes",
                core::mem::size_of_val(&key)
            );
            measure("import", || {
                VerifyingKey::<P>::try_from(black_box(encoded)).unwrap()
            });
            measure("prepared verify", || {
                black_box(&key).verify_with_context(black_box(&msg), &[], black_box(&sig))
            });
            measure("import + verify", || {
                VerifyingKey::<P>::try_from(black_box(encoded))
                    .unwrap()
                    .verify_with_context(black_box(&msg), &[], black_box(&sig))
            });
            measure("expand matrix", || matrix::<K, L>(black_box(rho)));

            // Isolated kernels on public coefficients. Their timings are not additive.
            let row = &key.key.matrix[0];
            let mut poly = row[0].clone();
            poly.ntt();
            poly.intt();
            assert_eq!(poly.0, row[0].0);
            measure("NTT", || black_box(&mut poly).ntt());
            measure("inverse NTT", || black_box(&mut poly).intt());
            measure("one row product", || {
                row_product(black_box(row), black_box(&key.key.matrix[1]))
            });
            measure("verification row reference", || {
                let mut result = row_product(black_box(row), black_box(&key.key.matrix[1]));
                result.sub(&poly.pointwise(&row[0]));
                result
            });
            measure("verification row fused", || {
                verification_product(
                    black_box(row),
                    black_box(&key.key.matrix[1]),
                    black_box(&poly),
                    black_box(&row[0]),
                )
            });
        }

        profile::<MlDsa44, 4, 4>();
        profile::<MlDsa65, 6, 5>();
    }

    #[test]
    fn signed_low_bits_at_hint_boundaries() {
        fn check<const GAMMA2: i32>() {
            let width = 2 * GAMMA2;
            for high in 0..(Q - 1) / width {
                for low in [1 - GAMMA2, -1, 0, 1, GAMMA2] {
                    let coefficient = (high * width + low).rem_euclid(Q);
                    assert_eq!(decompose::<GAMMA2>(coefficient), (high, low));
                }
            }
            // Only the interval that wraps to zero contains this extra residue.
            assert_eq!(decompose::<GAMMA2>(Q - GAMMA2), (0, -GAMMA2));
        }
        check::<95_232>();
        check::<261_888>();
    }

    #[test]
    fn fixed_groups_match_scalar_bit_order() {
        for bits in [4, 6, 10, 18, 20] {
            let mask = (1u32 << bits) - 1;
            let mut state = 0x8d12_4a73u32;
            let values: [u32; N] = array::from_fn(|i| {
                state = state.wrapping_mul(1_664_525).wrapping_add(1_013_904_223);
                match i % 8 {
                    0 => 0,
                    1 => 1,
                    2 => mask,
                    3 => mask - 1,
                    _ => state & mask,
                }
            });
            let mut expected = [0u8; N * 20 / 8];
            for (i, value) in values.iter().enumerate() {
                for bit in 0..bits {
                    expected[(i * bits + bit) / 8] |=
                        (((value >> bit) & 1) as u8) << ((i * bits + bit) % 8);
                }
            }
            let mut actual = [0; N * 20 / 8];
            let width = N * bits / 8;
            pack(&mut actual[..width], bits, |i| values[i]);
            assert_eq!(actual, expected, "{bits}-bit encoding");
            let mut next = 0;
            unpack(&expected[..width], bits, |i, value| {
                assert_eq!(i, next, "{bits}-bit callback order");
                next += 1;
                assert_eq!(value as u32, values[i], "{bits}-bit coefficient {i}");
            });
            assert_eq!(next, N, "{bits}-bit callback count");
        }
    }
}

#[test]
#[ignore = "exercises all 16,384 mask attempts, run in release mode"]
fn exhaustion_preserves_output() {
    let key = SigningKey::<super::MlDsa44>::from_seed(&[7; 32]);
    let mut output = [0x5a; 2420];
    // A zero response bound rejects every candidate in the real nonce loop.
    let reject = Params {
        beta: ML44.gamma1,
        ..ML44
    };
    let result = key.secret.sign::<95_232>(
        reject,
        &key.public.key,
        &[0x11; 32],
        &[],
        &[0; 32],
        &mut output,
    );
    assert!(result.is_err());
    assert_eq!(output, [0x5a; 2420]);
}

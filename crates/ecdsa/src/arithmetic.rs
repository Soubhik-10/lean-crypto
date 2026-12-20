//! Fixed-width arithmetic for the two curve fields and scalar orders.
//!
//! Limbs are little-endian. Runtime arithmetic uses fixed loop bounds and
//! conditional selection; it does not divide by a secret or index by its bits.
//! Montgomery reduction follows Algorithm 14.32 of the Handbook of Applied
//! Cryptography: <https://cacr.uwaterloo.ca/hac/about/chap14.pdf>.

use subtle::{Choice, ConditionallySelectable, ConstantTimeEq};
use zeroize::Zeroize;

/// A fixed-width unsigned integer. Supported widths have one through nine limbs.
#[derive(Clone, Copy, Debug, Eq, PartialEq)]
pub(crate) struct Uint<const N: usize>(pub(crate) [u64; N]);

impl<const N: usize> Uint<N> {
    pub(crate) const ZERO: Self = Self([0; N]);
    pub(crate) const ONE: Self = {
        let mut words = [0; N];
        words[0] = 1;
        Self(words)
    };

    /// Decodes at most `N * 8` bytes; callers validate the wire width first.
    pub(crate) fn from_be_bytes(bytes: &[u8]) -> Self {
        debug_assert!(bytes.len() <= N * 8);
        let mut words = [0; N];
        for (i, byte) in bytes.iter().rev().enumerate() {
            words[i / 8] |= u64::from(*byte) << ((i % 8) * 8);
        }
        Self(words)
    }

    /// Encodes the requested wire width, including leading zero bytes.
    pub(crate) fn write_be_bytes(self, bytes: &mut [u8]) {
        debug_assert!(bytes.len() <= N * 8);
        for (i, byte) in bytes.iter_mut().rev().enumerate() {
            *byte = (self.0[i / 8] >> ((i % 8) * 8)) as u8;
        }
    }

    /// Reads a bit at a public index.
    pub(crate) const fn bit(&self, index: usize) -> u8 {
        ((self.0[index / 64] >> (index % 64)) & 1) as u8
    }

    /// Reads a window at a public bit offset. The caller supplies a small width.
    pub(crate) const fn window(&self, start: usize, width: usize) -> u8 {
        let limb = start / 64;
        let shift = start % 64;
        let mut value = self.0[limb] >> shift;
        if shift + width > 64 && limb + 1 < N {
            value |= self.0[limb + 1] << (64 - shift);
        }
        (value & ((1 << width) - 1)) as u8
    }

    /// Ends up to four bits below a known set bit, selecting an odd public digit.
    pub(crate) fn odd_window(&self, top: usize) -> (usize, usize) {
        let mut bottom = top.saturating_sub(3);
        while self.bit(bottom) == 0 {
            bottom += 1;
        }
        (
            bottom,
            usize::from(self.window(bottom, top - bottom + 1) / 2),
        )
    }

    pub(crate) fn ct_eq(&self, other: &Self) -> Choice {
        <Self as ConstantTimeEq>::ct_eq(self, other)
    }

    pub(crate) fn ct_lt(&self, other: &Self) -> Choice {
        Choice::from(self.sub_with_borrow(*other).1 as u8)
    }

    pub(crate) fn add_with_carry(self, other: Self) -> (Self, u64) {
        let mut out = [0; N];
        let mut carry = 0u128;
        for (i, word) in out.iter_mut().enumerate() {
            let sum = u128::from(self.0[i]) + u128::from(other.0[i]) + carry;
            *word = sum as u64;
            carry = sum >> 64;
        }
        (Self(out), carry as u64)
    }

    fn sub_with_borrow(self, other: Self) -> (Self, u64) {
        let mut out = [0; N];
        let mut borrow = 0u128;
        for (i, word) in out.iter_mut().enumerate() {
            // Adding the radix keeps this subtraction within u128. Its high
            // word is one exactly when no borrow was needed.
            let difference =
                (1u128 << 64) + u128::from(self.0[i]) - u128::from(other.0[i]) - borrow;
            *word = difference as u64;
            borrow = 1 - (difference >> 64);
        }
        (Self(out), borrow as u64)
    }
}

impl<const N: usize> ConstantTimeEq for Uint<N> {
    fn ct_eq(&self, other: &Self) -> Choice {
        let mut difference = 0u64;
        for i in 0..N {
            difference |= self.0[i] ^ other.0[i];
        }
        difference.ct_eq(&0)
    }
}

impl<const N: usize> ConditionallySelectable for Uint<N> {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        let mut out = [0; N];
        for (i, word) in out.iter_mut().enumerate() {
            *word = u64::conditional_select(&a.0[i], &b.0[i], choice);
        }
        Self(out)
    }
}

impl<const N: usize> Zeroize for Uint<N> {
    fn zeroize(&mut self) {
        self.0.zeroize();
    }
}

/// An odd prime modulus and its Montgomery conversion constants.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Modulus<const N: usize> {
    pub(crate) modulus: Uint<N>,
    /// `-modulus[0]^-1 mod 2^64`.
    low_inverse: u64,
    /// `2^(128*N) mod modulus` in the canonical representation.
    radix_squared: Uint<N>,
    mersenne: bool,
}

impl<const N: usize> Modulus<N> {
    /// Precomputes constants from a public odd prime greater than two.
    pub(crate) const fn new(modulus: Uint<N>) -> Self {
        assert!(N > 0 && N <= 9);
        assert!(modulus.0[0] & 1 == 1);
        let mut inverse = 1u64;
        let mut i = 0;
        while i < 6 {
            inverse = inverse.wrapping_mul(2u64.wrapping_sub(modulus.0[0].wrapping_mul(inverse)));
            i += 1;
        }
        Self {
            modulus,
            low_inverse: inverse.wrapping_neg(),
            radix_squared: Self::shift_constant(Uint::ONE, modulus, N * 128),
            mersenne: false,
        }
    }

    /// Convert a reduced public constant to this field's representation at compile time.
    pub(crate) const fn encode_constant(&self, value: Uint<N>) -> Uint<N> {
        if self.mersenne {
            value
        } else {
            Self::shift_constant(value, self.modulus, N * 64)
        }
    }

    const fn shift_constant(mut value: Uint<N>, modulus: Uint<N>, bits: usize) -> Uint<N> {
        let mut i = 0;
        while i < bits {
            // Only constructor-time public constants take this branch. The
            // runtime add/subtract implementations below use Choice instead.
            let mut doubled = [0; N];
            let mut carry = 0u128;
            let mut j = 0;
            while j < N {
                let sum = (value.0[j] as u128) * 2 + carry;
                doubled[j] = sum as u64;
                carry = sum >> 64;
                j += 1;
            }
            let mut reduced = [0; N];
            let mut borrow = 0u128;
            j = 0;
            while j < N {
                let difference = (1u128 << 64) + doubled[j] as u128 - modulus.0[j] as u128 - borrow;
                reduced[j] = difference as u64;
                borrow = 1 - (difference >> 64);
                j += 1;
            }
            value = if carry != 0 || borrow == 0 {
                Uint(reduced)
            } else {
                Uint(doubled)
            };
            i += 1;
        }
        value
    }

    /// Adds operands whose sum is less than twice the modulus.
    pub(crate) fn add(&self, a: Uint<N>, b: Uint<N>) -> Uint<N> {
        let (sum, carry) = a.add_with_carry(b);
        let (reduced, borrow) = sum.sub_with_borrow(self.modulus);
        let subtract = Choice::from((carry | (borrow ^ 1)) as u8);
        Uint::conditional_select(&sum, &reduced, subtract)
    }

    /// Subtracts reduced operands in either domain.
    pub(crate) fn sub(&self, a: Uint<N>, b: Uint<N>) -> Uint<N> {
        let (difference, borrow) = a.sub_with_borrow(b);
        let (restored, _) = difference.add_with_carry(self.modulus);
        Uint::conditional_select(&difference, &restored, Choice::from(borrow as u8))
    }

    /// Multiplies residues in the field's representation.
    ///
    /// Computes `a * b * R^-1 mod modulus` for Montgomery residues.
    ///
    /// Reduced operands give a result below the modulus. Conversion may also
    /// supply one unreduced operand: its product must still be below `R*m`.
    pub(crate) fn mul(&self, a: Uint<N>, b: Uint<N>) -> Uint<N> {
        let mut product = [0u64; 20];
        for i in 0..N {
            let mut carry = 0u128;
            for j in 0..N {
                // The maximum is (2^64-1)^2 + 2*(2^64-1), or 2^128-1.
                let word =
                    u128::from(a.0[i]) * u128::from(b.0[j]) + u128::from(product[i + j]) + carry;
                product[i + j] = word as u64;
                carry = word >> 64;
            }
            product[i + N] = carry as u64;
        }
        let result = self.reduce_product(&mut product);
        product.zeroize();
        result
    }

    // Keep the product and its reduction in the same arithmetic frame.
    #[inline(always)]
    fn reduce_product(&self, product: &mut [u64; 20]) -> Uint<N> {
        if self.mersenne {
            return self.reduce_mersenne(product);
        }

        for i in 0..N {
            let factor = product[i].wrapping_mul(self.low_inverse);
            let mut carry = 0u128;
            for j in 0..N {
                let word = u128::from(factor) * u128::from(self.modulus.0[j])
                    + u128::from(product[i + j])
                    + carry;
                product[i + j] = word as u64;
                carry = word >> 64;
            }
            // Propagate through the entire remaining public-width buffer,
            // including the extra high limb. Carry must not be discarded when
            // the modulus occupies all N limbs (in particular P-384).
            for word in product.iter_mut().take(2 * N + 1).skip(i + N) {
                let sum = u128::from(*word) + carry;
                *word = sum as u64;
                carry = sum >> 64;
            }
        }
        let mut words = [0; N];
        words.copy_from_slice(&product[N..2 * N]);
        let candidate = Uint(words);
        let (reduced, borrow) = candidate.sub_with_borrow(self.modulus);
        // REDC is below 2*m, so at most one subtraction is needed. A high
        // limb of one represents the carry above the N-limb candidate.
        let subtract = Choice::from((product[2 * N] | (borrow ^ 1)) as u8);
        Uint::conditional_select(&candidate, &reduced, subtract)
    }

    fn reduce_mersenne(&self, product: &[u64; 20]) -> Uint<N> {
        // For p = 2^521 - 1, 2^521 is one modulo p. The high and low
        // halves of a product of two reduced values sum to less than 2p.
        let mut low = Uint::ZERO;
        low.0.copy_from_slice(&product[..N]);
        low.0[N - 1] &= 0x1ff;
        let high = Uint(core::array::from_fn(|i| {
            (product[i + N - 1] >> 9) | (product[i + N] << 55)
        }));
        self.add(low, high)
    }

    pub(crate) fn square(&self, a: Uint<N>) -> Uint<N> {
        // Use the Montgomery square only at the measured P-384 width.
        if N != 6 && !self.mersenne {
            return self.mul(a, a);
        }

        let mut product = [0u64; 20];
        // Accumulate each off-diagonal product once, then double the cross terms.
        for i in 0..N {
            let mut carry = 0u128;
            for j in i + 1..N {
                let word =
                    u128::from(a.0[i]) * u128::from(a.0[j]) + u128::from(product[i + j]) + carry;
                product[i + j] = word as u64;
                carry = word >> 64;
            }
            product[i + N] = carry as u64;
        }
        let mut carry = 0;
        for word in &mut product[..2 * N] {
            let high = *word >> 63;
            *word = (*word << 1) | carry;
            carry = high;
        }

        let mut carry = 0u128;
        for (i, limb) in a.0.iter().enumerate() {
            let square = u128::from(*limb) * u128::from(*limb);
            let low = u128::from(square as u64) + u128::from(product[2 * i]) + carry;
            let high = (square >> 64) + u128::from(product[2 * i + 1]) + (low >> 64);
            product[2 * i] = low as u64;
            product[2 * i + 1] = high as u64;
            carry = high >> 64;
        }
        let result = self.reduce_product(&mut product);
        product.zeroize();
        result
    }

    /// Converts any `N`-limb integer to a reduced field residue.
    #[allow(clippy::wrong_self_convention, reason = "conversion uses this modulus")]
    pub(crate) fn to_mont(&self, mut a: Uint<N>) -> Uint<N> {
        if self.mersenne {
            let mut high = Uint::ZERO;
            high.0[0] = a.0[N - 1] >> 9;
            a.0[N - 1] &= 0x1ff;
            return self.add(a, high);
        }
        self.mul(a, self.radix_squared)
    }

    #[allow(clippy::wrong_self_convention, reason = "conversion uses this modulus")]
    pub(crate) fn from_mont(&self, a: Uint<N>) -> Uint<N> {
        if self.mersenne {
            a
        } else {
            self.mul(a, Uint::ONE)
        }
    }

    /// Exponentiates with a public exponent and a potentially secret base.
    pub(crate) fn pow_public(&self, a: Uint<N>, exponent: Uint<N>) -> Uint<N> {
        let Some((limb, word)) = exponent
            .0
            .iter()
            .enumerate()
            .rev()
            .find(|(_, word)| **word != 0)
        else {
            return self.to_mont(Uint::ONE);
        };
        let top_bit = limb * 64 + (63 - word.leading_zeros() as usize);
        if exponent.0.iter().map(|word| word.count_ones()).sum::<u32>() == 1 {
            // In particular, P-521 square roots use the exponent 2^519.
            return (0..top_bit).fold(a, |value, _| self.square(value));
        }

        let mut powers = [self.to_mont(Uint::ONE); 16];
        powers[1] = a;
        for digit in 2..powers.len() {
            powers[digit] = self.mul(powers[digit - 1], a);
        }
        let top_window = top_bit / 4;
        let mut result = powers[usize::from(exponent.window(top_window * 4, 4))];
        for index in (0..top_window).rev() {
            for _ in 0..4 {
                result = self.square(result);
            }
            let digit = usize::from(exponent.window(index * 4, 4));
            if digit != 0 {
                result = self.mul(result, powers[digit]);
            }
        }
        for power in &mut powers {
            power.zeroize();
        }
        result
    }

    /// Inverts a Montgomery residue using the prime modulus. Zero maps to zero.
    pub(crate) fn invert(&self, a: Uint<N>) -> Uint<N> {
        let mut two = [0; N];
        two[0] = 2;
        let exponent = self.modulus.sub_with_borrow(Uint(two)).0;
        self.pow_public(a, exponent)
    }
}

#[cfg(any(feature = "p521", test))]
impl Modulus<9> {
    /// P-521 field coordinates use canonical residues and Mersenne reduction.
    pub(crate) const fn p521_field(modulus: Uint<9>) -> Self {
        let mut limb = 0;
        while limb < 8 {
            assert!(modulus.0[limb] == u64::MAX);
            limb += 1;
        }
        assert!(modulus.0[8] == 0x1ff);
        Self {
            modulus,
            low_inverse: 0,
            radix_squared: Uint::ONE,
            mersenne: true,
        }
    }
}

#[cfg(test)]
mod tests {
    use super::{Modulus, Uint};
    use num_bigint::BigUint;
    use subtle::ConditionallySelectable;

    fn big<const N: usize>(value: Uint<N>) -> BigUint {
        let mut bytes = [0; 72];
        value.write_be_bytes(&mut bytes[..N * 8]);
        BigUint::from_bytes_be(&bytes[..N * 8])
    }

    fn uint<const N: usize>(value: &BigUint) -> Uint<N> {
        Uint::from_be_bytes(&value.to_bytes_be())
    }

    fn next(seed: &mut u64) -> u64 {
        *seed ^= *seed << 13;
        *seed ^= *seed >> 7;
        *seed ^= *seed << 17;
        *seed
    }

    fn differential<const N: usize>(field: Modulus<N>, seed: &mut u64) {
        let modulus = field.modulus;
        let m = big(modulus);
        let one = BigUint::from(1u8);
        let radix = &one << (N * 64);
        let expected_radix_squared = (&radix * &radix) % &m;
        if !field.mersenne {
            assert_eq!(big(field.radix_squared), expected_radix_squared);
            assert_eq!(modulus.0[0].wrapping_mul(field.low_inverse), u64::MAX);
        }
        let boundary = [
            BigUint::from(0u8),
            one.clone(),
            &m - &one,
            &m - BigUint::from(2u8),
            &m >> 1,
            (&m >> 1) + &one,
        ];
        let check = |a: &BigUint, b: &BigUint| {
            let ua = uint(a);
            let ub = uint(b);
            assert_eq!(bool::from(ua.ct_lt(&ub)), a < b);
            assert_eq!(bool::from(ua.ct_eq(&ub)), a == b);
            assert_eq!(big(field.add(ua, ub)), (a + b) % &m);
            assert_eq!(big(field.sub(ua, ub)), (a + &m - b) % &m);
            let ma = field.to_mont(ua);
            let mb = field.to_mont(ub);
            assert_eq!(big(field.from_mont(ma)), *a);
            assert_eq!(big(field.from_mont(field.mul(ma, mb))), (a * b) % &m);
            assert_eq!(big(field.from_mont(field.square(ma))), (a * a) % &m);
        };
        for a in &boundary {
            let mont = field.to_mont(uint(a));
            let inverse = field.from_mont(field.invert(mont));
            assert_eq!(big(inverse), a.modpow(&(&m - BigUint::from(2u8)), &m));
            for b in &boundary {
                check(a, b);
            }
        }
        for i in 0..128 {
            let a = big(Uint::<N>(core::array::from_fn(|_| next(seed)))) % &m;
            let b = big(Uint::<N>(core::array::from_fn(|_| next(seed)))) % &m;
            check(&a, &b);
            if i < 4 {
                let mont = field.to_mont(uint(&a));
                let inverse = field.from_mont(field.invert(mont));
                assert_eq!(big(inverse), a.modpow(&(&m - BigUint::from(2u8)), &m));
            }
        }
        let unreduced = Uint([u64::MAX; N]);
        assert_eq!(
            big(field.from_mont(field.to_mont(unreduced))),
            big(unreduced) % &m
        );
        assert_eq!(field.invert(Uint::ZERO), Uint::ZERO);
    }

    #[test]
    fn modular_arithmetic_matches_independent_integers_at_curve_widths() {
        let mut seed = 0xd7a5_f1e3_492c_68b0;
        // P-384 field and scalar order.
        differential(
            Modulus::new(Uint([
                0x0000_0000_ffff_ffff,
                0xffff_ffff_0000_0000,
                0xffff_ffff_ffff_fffe,
                u64::MAX,
                u64::MAX,
                u64::MAX,
            ])),
            &mut seed,
        );
        differential(
            Modulus::new(Uint([
                0xecec_196a_ccc5_2973,
                0x581a_0db2_48b0_a77a,
                0xc763_4d81_f437_2ddf,
                u64::MAX,
                u64::MAX,
                u64::MAX,
            ])),
            &mut seed,
        );
        // P-521 uses nine limbs, including 55 unused high bits.
        differential(
            Modulus::p521_field(Uint([
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                0x1ff,
            ])),
            &mut seed,
        );
        differential(
            Modulus::new(Uint([
                0xbb6f_b71e_9138_6409,
                0x3bb5_c9b8_899c_47ae,
                0x7fcc_0148_f709_a5d0,
                0x5186_8783_bf2f_966b,
                0xffff_ffff_ffff_fffa,
                u64::MAX,
                u64::MAX,
                u64::MAX,
                0x1ff,
            ])),
            &mut seed,
        );
    }

    #[test]
    fn carries_borrows_and_short_encodings_preserve_every_bit() {
        let mut seed = 0x8157_6a3c_fed2_9840;
        for m in [3, 17, 0x8000_0000_0000_0001, 0xffff_ffff_ffff_ffc5] {
            differential(Modulus::new(Uint([m])), &mut seed);
        }
        let bytes = [0xa5; 66];
        let number = Uint::<9>::from_be_bytes(&bytes);
        let mut output = [0; 66];
        number.write_be_bytes(&mut output);
        assert_eq!(output, bytes);
        for i in 0..528 {
            assert_eq!(number.bit(i), (0xa5 >> (i % 8)) & 1);
        }
        assert_eq!(
            Uint::conditional_select(&Uint::<9>::ZERO, &number, 0u8.into()),
            Uint::ZERO
        );
        assert_eq!(
            Uint::conditional_select(&Uint::<9>::ZERO, &number, 1u8.into()),
            number
        );
    }

    #[cfg(all(feature = "p384", feature = "p521"))]
    #[test]
    #[ignore = "release measurement"]
    fn fixed_moduli_timings() {
        extern crate std;

        use crate::constants::{p384, p521};
        use std::{hint::black_box, println, time::Instant};

        fn measure<const N: usize>(
            name: &str,
            operation: &str,
            iterations: usize,
            value: Uint<N>,
            mut run: impl FnMut(Uint<N>) -> Uint<N>,
        ) {
            let mut samples = [0; 9];
            for elapsed in &mut samples {
                let start = Instant::now();
                let mut input = black_box(value);
                for _ in 0..iterations {
                    input = black_box(run(input));
                }
                *elapsed = start.elapsed().as_nanos() / iterations as u128;
            }
            samples.sort_unstable();
            println!(
                "{name} {operation}: {} ns [{}, {}]",
                samples[4], samples[0], samples[8]
            );
        }

        fn modulus<const N: usize>(name: &str, field: Modulus<N>) {
            let mut seed = 0xd7a5_f1e3_492c_68b0;
            let field = black_box(field);
            let value = field.to_mont(Uint(core::array::from_fn(|_| next(&mut seed))));
            measure(name, "multiply", 8192, value, |a| field.mul(a, value));
            measure(name, "square", 8192, value, |a| field.square(a));
            measure(name, "invert", 128, value, |a| field.invert(a));
        }

        modulus("P-384 field", Modulus::new(p384::FIELD_PRIME));
        modulus("P-384 order", Modulus::new(p384::SCALAR_ORDER));
        modulus("P-521 field", Modulus::p521_field(p521::FIELD_PRIME));
        modulus("P-521 order", Modulus::new(p521::SCALAR_ORDER));
    }
}

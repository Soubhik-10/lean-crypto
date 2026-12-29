//! Jacobian arithmetic for the two short-Weierstrass curves with `a = -3`.

use crate::arithmetic::{Modulus, Uint};
use subtle::{Choice, ConditionallySelectable};
use zeroize::Zeroize;

/// Curve parameters with a read-only fixed-base table for signing and key generation.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Curve<const N: usize> {
    pub(crate) field: Modulus<N>,
    pub(crate) order: Modulus<N>,
    pub(crate) b: Uint<N>,
    pub(crate) table: &'static GeneratorTable<N>,
    pub(crate) bits: usize,
    pub(crate) bytes: usize,
}

/// The nonzero combinations of the fixed-base comb columns.
/// All entries share the same projective Z coordinate.
#[derive(Debug)]
pub(crate) struct GeneratorTable<const N: usize> {
    points: [(Uint<N>, Uint<N>); 15],
    one: Uint<N>,
    columns: usize,
}

impl<const N: usize> GeneratorTable<N> {
    pub(crate) const fn new<const ENTRIES: usize>(
        field: &Modulus<N>,
        points: [(Uint<N>, Uint<N>); ENTRIES],
    ) -> Self {
        assert!(ENTRIES == 7 || ENTRIES == 15);
        let mut encoded = [(Uint::ZERO, Uint::ZERO); 15];
        let mut i = 0;
        while i < points.len() {
            encoded[i].0 = field.encode_constant(points[i].0);
            encoded[i].1 = field.encode_constant(points[i].1);
            i += 1;
        }
        Self {
            points: encoded,
            one: field.encode_constant(Uint::ONE),
            columns: if ENTRIES == 7 { 3 } else { 4 },
        }
    }

    fn select(&self, digit: u8) -> Point<N> {
        use subtle::ConstantTimeEq;

        // Zero selects infinity. Always scan every nonzero entry, including for zero.
        let mut selected = Point::identity();
        for (index, (x, y)) in self.points[..(1 << self.columns) - 1].iter().enumerate() {
            let take = digit.ct_eq(&(index as u8 + 1));
            selected.x.conditional_assign(x, take);
            selected.y.conditional_assign(y, take);
        }
        selected.z.conditional_assign(&self.one, !digit.ct_eq(&0));
        selected
    }
}

/// `x / z², y / z³`, with coordinates in the field representation. Every `z = 0` is infinity.
#[derive(Clone, Copy, Debug)]
pub(crate) struct Point<const N: usize> {
    x: Uint<N>,
    y: Uint<N>,
    z: Uint<N>,
}

impl<const N: usize> ConditionallySelectable for Point<N> {
    fn conditional_select(a: &Self, b: &Self, choice: Choice) -> Self {
        Self {
            x: Uint::conditional_select(&a.x, &b.x, choice),
            y: Uint::conditional_select(&a.y, &b.y, choice),
            z: Uint::conditional_select(&a.z, &b.z, choice),
        }
    }
}

impl<const N: usize> Zeroize for Point<N> {
    fn zeroize(&mut self) {
        self.x.0.zeroize();
        self.y.0.zeroize();
        self.z.0.zeroize();
    }
}

impl<const N: usize> Curve<N> {
    pub(crate) const fn generator(&self) -> Point<N> {
        let (x, y) = self.table.points[0];
        Point {
            x,
            y,
            z: self.table.one,
        }
    }

    /// Fixed-base comb with a constant-time scan of every nonzero digit.
    /// Each doubling advances every column. Unused high bits are zero.
    pub(crate) fn mul_generator(&self, mut scalar: Uint<N>) -> Point<N> {
        let rows = self.bits.div_ceil(self.table.columns);
        let mut result = Point::identity();
        for row in (0..rows).rev() {
            let doubled = result.double(self);
            result.zeroize();
            result = doubled;
            let mut digit = 0;
            for column in 0..self.table.columns {
                digit |= scalar.bit(row + column * rows) << column;
            }
            let mut selected = self.table.select(digit);
            let sum = result.add_mixed(&selected, self);
            result.zeroize();
            selected.zeroize();
            result = sum;
        }
        scalar.zeroize();
        result
    }

    /// Decode public affine coordinates, requiring canonical encodings and curve membership.
    pub(crate) fn point_from_affine(&self, x: Uint<N>, y: Uint<N>) -> Option<Point<N>> {
        let f = &self.field;
        if !bool::from(x.ct_lt(&f.modulus) & y.ct_lt(&f.modulus)) {
            return None;
        }
        let x = f.to_mont(x);
        let y = f.to_mont(y);
        if !bool::from(f.square(y).ct_eq(&self.rhs(x))) {
            return None;
        }
        Some(Point {
            x,
            y,
            z: f.to_mont(Uint::ONE),
        })
    }

    /// Recover a public point and its canonical y coordinate from SEC1 x and parity.
    pub(crate) fn decompress(&self, x: Uint<N>, parity: u8) -> Option<(Point<N>, Uint<N>)> {
        let f = &self.field;
        if !bool::from(x.ct_lt(&f.modulus)) {
            return None;
        }
        let x = f.to_mont(x);
        let rhs = self.rhs(x);
        let mut y = f.pow_public(rhs, sqrt_exponent(f.modulus));
        if !bool::from(f.square(y).ct_eq(&rhs)) {
            return None;
        }
        // SEC1 selects the root by its canonical low bit. Negation preserves
        // the checked square, so keep the field coordinates for verification.
        let mut canonical_y = f.from_mont(y);
        if canonical_y.bit(0) != parity {
            canonical_y = f.sub(Uint::ZERO, canonical_y);
            y = f.sub(Uint::ZERO, y);
            if canonical_y.bit(0) != parity {
                return None;
            }
        }
        let point = Point {
            x,
            y,
            z: f.to_mont(Uint::ONE),
        };
        Some((point, canonical_y))
    }

    /// Evaluate x³ - 3x + b in the field representation.
    fn rhs(&self, x: Uint<N>) -> Uint<N> {
        let f = &self.field;
        let three_x = f.add(f.add(x, x), x);
        f.add(f.sub(f.mul(f.square(x), x), three_x), f.to_mont(self.b))
    }
}

fn sqrt_exponent<const N: usize>(modulus: Uint<N>) -> Uint<N> {
    // Both field primes are 3 mod 4 and p + 1 fits in the limb width.
    let mut result = modulus;
    let mut carry = true;
    for limb in &mut result.0 {
        let (sum, next) = limb.overflowing_add(u64::from(carry));
        *limb = sum;
        carry = next;
    }
    let mut high = 0;
    for limb in result.0.iter_mut().rev() {
        let next = *limb << 62;
        *limb = (*limb >> 2) | high;
        high = next;
    }
    result
}

impl<const N: usize> Point<N> {
    pub(crate) const fn identity() -> Self {
        Self {
            x: Uint::ZERO,
            y: Uint::ZERO,
            z: Uint::ZERO,
        }
    }

    /// EFD `dbl-2001-b` for `a = -3`, including infinity and points with `y = 0`.
    /// <https://www.hyperelliptic.org/EFD/g1p/auto-shortw-jacobian-3.html#doubling-dbl-2001-b>
    pub(crate) fn double(&self, curve: &Curve<N>) -> Self {
        let f = &curve.field;
        let delta = f.square(self.z);
        let gamma = f.square(self.y);
        let beta = f.mul(self.x, gamma);
        let product = f.mul(f.sub(self.x, delta), f.add(self.x, delta));
        let alpha = f.add(f.add(product, product), product);
        let twice_beta = f.add(beta, beta);
        let four_beta = f.add(twice_beta, twice_beta);
        let eight_beta = f.add(four_beta, four_beta);
        let x = f.sub(f.square(alpha), eight_beta);
        let z = f.sub(f.sub(f.square(f.add(self.y, self.z)), gamma), delta);
        let gamma_square = f.square(gamma);
        let twice_gamma_square = f.add(gamma_square, gamma_square);
        let four_gamma_square = f.add(twice_gamma_square, twice_gamma_square);
        let eight_gamma_square = f.add(four_gamma_square, four_gamma_square);
        let y = f.sub(f.mul(alpha, f.sub(four_beta, x)), eight_gamma_square);
        let result = Self { x, y, z };
        Self::conditional_select(&result, &Self::identity(), z.ct_eq(&Uint::ZERO))
    }

    /// EFD `add-1998-cmo-2` for distinct finite points.
    /// <https://www.hyperelliptic.org/EFD/g1p/auto-shortw-jacobian-3.html#addition-add-1998-cmo-2>
    fn add_distinct(&self, other: &Self, curve: &Curve<N>) -> (Self, Choice, Choice) {
        let f = &curve.field;
        let z1_squared = f.square(self.z);
        let z2_squared = f.square(other.z);
        let u1 = f.mul(self.x, z2_squared);
        let u2 = f.mul(other.x, z1_squared);
        let s1 = f.mul(f.mul(self.y, other.z), z2_squared);
        let s2 = f.mul(f.mul(other.y, self.z), z1_squared);
        let h = f.sub(u2, u1);
        let h_squared = f.square(h);
        let h_cubed = f.mul(h, h_squared);
        let r = f.sub(s2, s1);
        let v = f.mul(u1, h_squared);
        let x = f.sub(f.sub(f.square(r), h_cubed), f.add(v, v));
        let y = f.sub(f.mul(r, f.sub(v, x)), f.mul(s1, h_cubed));
        let z = f.mul(f.mul(self.z, other.z), h);

        (Self { x, y, z }, h.ct_eq(&Uint::ZERO), r.ct_eq(&Uint::ZERO))
    }

    /// Handles exceptional cases with conditional selection for secret multiplication.
    #[cfg(test)]
    pub(crate) fn add(&self, other: &Self, curve: &Curve<N>) -> Self {
        let (mut result, same_x, same_y) = self.add_distinct(other, curve);
        // The generic formula does not cover equal inputs. Always calculate the
        // double so neither that case nor the scalar's leading zeroes branch.
        let doubled = self.double(curve);
        result = Self::conditional_select(&result, &doubled, same_x & same_y);
        result = Self::conditional_select(&result, &Self::identity(), same_x & !same_y);
        result = Self::conditional_select(&result, other, self.z.ct_eq(&Uint::ZERO));
        Self::conditional_select(&result, self, other.z.ct_eq(&Uint::ZERO))
    }

    /// The fixed-base selector returns an affine point or infinity. Specialize
    /// add_distinct for z2 = 1, retaining the same constant-time exceptional cases.
    fn add_mixed(&self, other: &Self, curve: &Curve<N>) -> Self {
        let f = &curve.field;
        let z_squared = f.square(self.z);
        let h = f.sub(f.mul(other.x, z_squared), self.x);
        let r = f.sub(f.mul(f.mul(other.y, self.z), z_squared), self.y);
        let h_squared = f.square(h);
        let h_cubed = f.mul(h, h_squared);
        let v = f.mul(self.x, h_squared);
        let x = f.sub(f.sub(f.square(r), h_cubed), f.add(v, v));
        let y = f.sub(f.mul(r, f.sub(v, x)), f.mul(self.y, h_cubed));
        let z = f.mul(self.z, h);
        let same_x = h.ct_eq(&Uint::ZERO);
        let same_y = r.ct_eq(&Uint::ZERO);
        let mut result = Self { x, y, z };
        result = Self::conditional_select(&result, &self.double(curve), same_x & same_y);
        result = Self::conditional_select(&result, &Self::identity(), same_x & !same_y);
        result = Self::conditional_select(&result, other, self.z.ct_eq(&Uint::ZERO));
        Self::conditional_select(&result, self, other.z.ct_eq(&Uint::ZERO))
    }

    /// Handles exceptional cases early when both points are public.
    fn add_public(&self, other: &Self, curve: &Curve<N>) -> Self {
        if self.z == Uint::ZERO {
            return *other;
        }
        if other.z == Uint::ZERO {
            return *self;
        }
        let (result, same_x, same_y) = self.add_distinct(other, curve);
        if !bool::from(same_x) {
            result
        } else if bool::from(same_y) {
            self.double(curve)
        } else {
            Self::identity()
        }
    }

    fn odd_multiples(&self, curve: &Curve<N>) -> [Self; 8] {
        let double = self.double(curve);
        let mut multiples = [*self; 8];
        for digit in 1..multiples.len() {
            multiples[digit] = multiples[digit - 1].add_public(&double, curve);
        }
        multiples
    }

    /// Computes a sum of two scalar multiples with one doubling pass, on public inputs only.
    pub(crate) fn mul_add_public(
        &self,
        a: Uint<N>,
        other: &Self,
        b: Uint<N>,
        curve: &Curve<N>,
    ) -> Self {
        let tables = [self.odd_multiples(curve), other.odd_multiples(curve)];
        // Public width-5 signed windows reuse the eight positive odd multiples.
        // One extra bit retains the carry from a negative low window.
        let mut digits = [[0i8; 9 * 64 + 1]; 2];
        for (mut scalar, output) in [a, b].into_iter().zip(&mut digits) {
            for digit in output.iter_mut().take(curve.bits + 1) {
                let mut carry = 0;
                if scalar.bit(0) != 0 {
                    let low = (scalar.0[0] & 31) as i8;
                    *digit = if low >= 16 { low - 32 } else { low };
                    let mut small = Uint::ZERO;
                    small.0[0] = u64::from(digit.unsigned_abs());
                    if *digit < 0 {
                        (scalar, carry) = scalar.add_with_carry(small);
                    } else {
                        scalar = scalar.sub_with_borrow(small).0;
                    }
                }
                let mut high = carry << 63;
                for limb in scalar.0.iter_mut().rev() {
                    let next = *limb << 63;
                    *limb = (*limb >> 1) | high;
                    high = next;
                }
            }
        }
        let mut result = Self::identity();
        for bit in (0..=curve.bits).rev() {
            result = result.double(curve);
            for (table, digits) in tables.iter().zip(&digits) {
                let digit = digits[bit];
                if digit != 0 {
                    let mut selected = table[usize::from(digit.unsigned_abs() / 2)];
                    if digit < 0 {
                        selected.y = curve.field.sub(Uint::ZERO, selected.y);
                    }
                    result = result.add_public(&selected, curve);
                }
            }
        }
        result
    }

    #[cfg(all(test, feature = "p384", feature = "p521"))]
    pub(crate) fn mul_add_public_reference(
        &self,
        a: Uint<N>,
        other: &Self,
        b: Uint<N>,
        curve: &Curve<N>,
    ) -> Self {
        let tables = [self.odd_multiples(curve), other.odd_multiples(curve)];
        let mut pending = [(curve.bits, 0); 2];
        let mut result = Self::identity();
        for bit in (0..curve.bits).rev() {
            result = result.double(curve);
            for (index, scalar) in [&a, &b].into_iter().enumerate() {
                let next = &mut pending[index];
                if bit < next.0 && scalar.bit(bit) != 0 {
                    let mut bottom = bit.saturating_sub(3);
                    while scalar.bit(bottom) == 0 {
                        bottom += 1;
                    }
                    *next = (
                        bottom,
                        usize::from(scalar.window(bottom, bit - bottom + 1) / 2),
                    );
                }
                if bit == next.0 {
                    result = result.add_public(&tables[index][next.1], curve);
                }
            }
        }
        result
    }

    /// Checks the public signature x-coordinate without converting out of projective space.
    pub(crate) fn has_signature_x(&self, r: Uint<N>, curve: &Curve<N>) -> bool {
        if self.z == Uint::ZERO {
            return false;
        }
        // Each supported curve has p < 2n, so x mod n is r only for x = r or r + n.
        let f = &curve.field;
        let z_squared = f.square(self.z);
        if self.x == f.mul(f.to_mont(r), z_squared) {
            return true;
        }
        let (alternate, carry) = r.add_with_carry(curve.order.modulus);
        carry == 0
            && bool::from(alternate.ct_lt(&f.modulus))
            && self.x == f.mul(f.to_mont(alternate), z_squared)
    }

    pub(crate) fn affine_x(&self, curve: &Curve<N>) -> Option<Uint<N>> {
        self.affine_with(curve, |x, _, _| x)
    }

    pub(crate) fn to_affine(self, curve: &Curve<N>) -> Option<(Uint<N>, Uint<N>)> {
        self.affine_with(curve, |x, inverse, inverse_squared| {
            let f = &curve.field;
            let y = f.from_mont(f.mul(f.mul(self.y, inverse_squared), inverse));
            (x, y)
        })
    }

    fn affine_with<T>(
        &self,
        curve: &Curve<N>,
        finish: impl FnOnce(Uint<N>, Uint<N>, Uint<N>) -> T,
    ) -> Option<T> {
        let f = &curve.field;
        // Perform the same inversion even for infinity. The Option exposes only
        // whether the result is infinity, which callers must reject explicitly.
        let inverse = f.invert(self.z);
        let inverse_squared = f.square(inverse);
        let x = f.from_mont(f.mul(self.x, inverse_squared));
        let result = finish(x, inverse, inverse_squared);
        if bool::from(self.z.ct_eq(&Uint::ZERO)) {
            None
        } else {
            Some(result)
        }
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    // A small nonsingular a=-3 curve lets an independent affine implementation
    // exhaust every point pair, including equal, inverse and y=0 inputs.
    const FIELD: Modulus<1> = Modulus::new(Uint([97]));
    const TEST_CURVE: Curve<1> = Curve {
        field: FIELD,
        order: FIELD,
        b: Uint([5]),
        table: &GeneratorTable::new(
            &FIELD,
            [
                (Uint([1]), Uint([10])),
                (Uint([51]), Uint([96])),
                (Uint([88]), Uint([46])),
                (Uint([62]), Uint([20])),
                (Uint([23]), Uint([50])),
                (Uint([63]), Uint([31])),
                (Uint([45]), Uint([94])),
            ],
        ),
        bits: 7,
        bytes: 1,
    };

    fn residue(value: i64) -> i64 {
        value.rem_euclid(97)
    }

    fn affine_add(p: Option<(i64, i64)>, q: Option<(i64, i64)>) -> Option<(i64, i64)> {
        let (Some((px, py)), Some((qx, qy))) = (p, q) else {
            return p.or(q);
        };
        if px == qx && residue(py + qy) == 0 {
            return None;
        }
        let (numerator, denominator) = if p == q {
            (residue(3 * px * px - 3), residue(2 * py))
        } else {
            (residue(qy - py), residue(qx - px))
        };
        let inverse = (1..97).find(|x| residue(denominator * x) == 1).unwrap();
        let slope = residue(numerator * inverse);
        let x = residue(slope * slope - px - qx);
        Some((x, residue(slope * (px - x) - py)))
    }

    fn point(p: Option<(i64, i64)>) -> Point<1> {
        p.map_or_else(Point::identity, |(x, y)| {
            TEST_CURVE
                .point_from_affine(Uint([x as u64]), Uint([y as u64]))
                .unwrap()
        })
    }

    fn affine(p: Point<1>) -> Option<(i64, i64)> {
        p.to_affine(&TEST_CURVE)
            .map(|(x, y)| (x.0[0] as i64, y.0[0] as i64))
    }

    #[test]
    fn jacobian_arithmetic_matches_exhaustive_affine_addition() {
        let mut points = [None; 120];
        let mut count = 1;
        for x in 0..97 {
            for y in 0..97 {
                if residue(y * y) == residue(x * x * x - 3 * x + 5) {
                    points[count] = Some((x, y));
                    count += 1;
                }
            }
        }
        for &p in &points[..count] {
            assert_eq!(affine(point(p).double(&TEST_CURVE)), affine_add(p, p));
            for &q in &points[..count] {
                assert_eq!(
                    affine(point(p).add(&point(q), &TEST_CURVE)),
                    affine_add(p, q)
                );
                assert_eq!(
                    affine(point(p).add_mixed(&point(q), &TEST_CURVE)),
                    affine_add(p, q)
                );
            }
        }
        let generator = TEST_CURVE.generator();
        let mut expected = None;
        let mut projective = Point::identity();
        for scalar in 0..128 {
            assert_eq!(affine(TEST_CURVE.mul_generator(Uint([scalar]))), expected);
            assert_eq!(affine(projective), expected);
            assert_eq!(
                projective.affine_x(&TEST_CURVE),
                expected.map(|(x, _)| Uint([x as u64]))
            );
            projective = projective.add(&generator, &TEST_CURVE);
            expected = affine_add(expected, Some((1, 10)));
        }
        assert!(
            TEST_CURVE
                .point_from_affine(Uint([97]), Uint([10]))
                .is_none()
        );
        assert!(
            TEST_CURVE
                .point_from_affine(Uint([1]), Uint([97]))
                .is_none()
        );
        assert!(TEST_CURVE.point_from_affine(Uint([0]), Uint([0])).is_none());

        let twice = generator.double(&TEST_CURVE);
        for (a, b) in [
            (0, 0),
            (0, 17),
            (13, 0),
            (15, 17),
            (31, 32),
            (63, 95),
            (127, 126),
        ] {
            assert_eq!(
                affine(generator.mul_add_public(Uint([a]), &twice, Uint([b]), &TEST_CURVE)),
                affine(TEST_CURVE.mul_generator(Uint([a])).add(
                    &TEST_CURVE.mul_generator(Uint([b])).double(&TEST_CURVE),
                    &TEST_CURVE
                )),
            );
        }

        // Reduce x across the scalar modulus, including points with x >= n.
        let check_curve = Curve {
            order: Modulus::new(Uint([71])),
            ..TEST_CURVE
        };
        assert!(!Point::identity().has_signature_x(Uint([0]), &check_curve));
        for &(x, y) in points[..count].iter().flatten() {
            let p = point(Some((x, y)));
            assert!(p.has_signature_x(Uint([x as u64 % 71]), &check_curve));
            assert!(!p.has_signature_x(Uint([(x as u64 + 1) % 71]), &check_curve));
        }
    }

    #[test]
    #[cfg(all(feature = "p384", feature = "p521"))]
    fn four_column_tables_match_reference_keys() {
        extern crate std;
        fn check<const N: usize>(curve: &Curve<N>, reference: impl Fn(&[u8]) -> std::vec::Vec<u8>) {
            let rows = curve.bits.div_ceil(4);
            for digit in 1..16u8 {
                let mut scalar = Uint::ZERO;
                for column in 0..4 {
                    if digit & (1 << column) != 0 {
                        let bit = column * rows;
                        scalar.0[bit / 64] |= 1 << (bit % 64);
                    }
                }
                let (x, y) = curve.mul_generator(scalar).to_affine(curve).unwrap();
                let mut bytes = [0; 72];
                scalar.write_be_bytes(&mut bytes[..curve.bytes]);
                let expected = reference(&bytes[..curve.bytes]);
                let mut actual = std::vec![4; 1 + 2 * curve.bytes];
                x.write_be_bytes(&mut actual[1..1 + curve.bytes]);
                y.write_be_bytes(&mut actual[1 + curve.bytes..]);
                assert_eq!(actual, expected);
            }
        }
        check(&crate::p384::CURVE, |bytes| {
            p384_reference::ecdsa::SigningKey::from_slice(bytes)
                .unwrap()
                .verifying_key()
                .to_sec1_point(false)
                .as_bytes()
                .to_vec()
        });
        check(&crate::p521::CURVE, |bytes| {
            p521_reference::ecdsa::SigningKey::from_slice(bytes)
                .unwrap()
                .verifying_key()
                .to_sec1_point(false)
                .as_bytes()
                .to_vec()
        });
    }
}

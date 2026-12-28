"""Match the indexed ECDSA loops independently of the enclosing source hashes."""

import re


def arithmetic_bindings(source, carry, mask, right, left, claims=None):
    def require(method, expected):
        bodies = re.findall(r"^    (?:pub\(crate\) )?(?:const )?fn " + method
                           + r"\b[^{]+\{(.*?)^    \}", source, re.S | re.M)
        if method == "ct_eq":
            wrapper, body = bodies
            if wrapper.split() != "<Self as ConstantTimeEq>::ct_eq(self, other)".split():
                raise ValueError("unexpected equality dispatch")
        else:
            body, = bodies
        if re.sub(r"//[^\n]*", "", body).split() != expected.split():
            raise ValueError("unexpected arithmetic loop: " + method)
        if claims is not None and method not in ("new", "p521_field"):
            # The indexed results cover the matched word operations. The
            # conversion and inversion claims are specific to P-384.
            witness = {
                "from_be_bytes": "Conversion.read_eq", "write_be_bytes": "Conversion.emit_eq",
                "ct_eq": "Conversion.predicates", "ct_lt": "Conversion.predicates",
                "conditional_select": "Conversion.select_eq",
                "add_with_carry": "Indexed.add_words", "sub_with_borrow": "Indexed.sub_words",
                "reduce_product": "Indexed.reduce_eq", "shift_constant": "Indexed.shift_eq",
                "to_mont": "P384.convert", "from_mont": "P384.convert",
                "pow_public": "Indexed.pow_eq", "invert": "P384.invert",
                "reduce_mersenne": "P521.field_fold",
            }.get(method, f"Indexed.{method}_eq")
            claims.add(("ecdsa/src/arithmetic.rs", method, "Ecdsa." + witness))
            if method == "ct_eq":
                claims.add(("ecdsa/src/arithmetic.rs", "ct_eq#2", "Ecdsa." + witness))

    require("from_be_bytes", """
        debug_assert!(bytes.len() <= N * 8);
        let mut words = [0; N];
        for (i, byte) in bytes.iter().rev().enumerate() {
            words[i / 8] |= u64::from(*byte) << ((i % 8) * 8);
        }
        Self(words)
    """)
    require("write_be_bytes", """
        debug_assert!(bytes.len() <= N * 8);
        for (i, byte) in bytes.iter_mut().rev().enumerate() {
            *byte = (self.0[i / 8] >> ((i % 8) * 8)) as u8;
        }
    """)
    require("ct_eq", """
        let mut difference = 0u64;
        for i in 0..N {
            difference |= self.0[i] ^ other.0[i];
        }
        difference.ct_eq(&0)
    """)
    require("ct_lt", "Choice::from(self.sub_with_borrow(*other).1 as u8)")
    require("conditional_select", """
        let mut out = [0; N];
        for (i, word) in out.iter_mut().enumerate() {
            *word = u64::conditional_select(&a.0[i], &b.0[i], choice);
        }
        Self(out)
    """)
    digit, = re.findall(r"two\[0\] = (\d+);", source)
    require("mul", """
        let mut product = [0u64; 20];
        for i in 0..N {
            let mut carry = 0u128;
            for j in 0..N {
                let word = u128::from(a.0[i]) * u128::from(b.0[j]) + u128::from(product[i + j]) + carry;
                product[i + j] = word as u64;
                carry = word >> 64;
            }
            product[i + N] = carry as u64;
        }
        let result = self.reduce_product(&mut product);
        product.zeroize();
        result
    """)
    require("square", """
        if N != 6 && !self.mersenne {
            return self.mul(a, a);
        }
        let mut product = [0u64; 20];
        for i in 0..N {
            let mut carry = 0u128;
            for j in i + 1..N {
                let word = u128::from(a.0[i]) * u128::from(a.0[j]) + u128::from(product[i + j]) + carry;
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
    """)
    route, = re.findall(r"if (!?)self\.mersenne \{\s+return self\.reduce_mersenne\(product\);", source)
    require("reduce_product", """
        if FLAGself.mersenne {
            return self.reduce_mersenne(product);
        }
        for i in 0..N {
            let factor = product[i].wrapping_mul(self.low_inverse);
            let mut carry = 0u128;
            for j in 0..N {
                let word = u128::from(factor) * u128::from(self.modulus.0[j]) + u128::from(product[i + j]) + carry;
                product[i + j] = word as u64;
                carry = word >> 64;
            }
            for word in product.iter_mut().take(2 * N + CARRY).skip(i + N) {
                let sum = u128::from(*word) + carry;
                *word = sum as u64;
                carry = sum >> 64;
            }
        }
        let mut words = [0; N];
        words.copy_from_slice(&product[N..2 * N]);
        let candidate = Uint(words);
        let (reduced, borrow) = candidate.sub_with_borrow(self.modulus);
        let subtract = Choice::from((product[2 * N] | (borrow ^ 1)) as u8);
        Uint::conditional_select(&candidate, &reduced, subtract)
    """.replace("CARRY", carry).replace("FLAG", route))
    require("new", """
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
    """)
    require("shift_constant", """
        let mut i = 0;
        while i < bits {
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
    """)
    require("add_with_carry", """
        let mut out = [0; N];
        let mut carry = 0u128;
        for (i, word) in out.iter_mut().enumerate() {
            let sum = u128::from(self.0[i]) + u128::from(other.0[i]) + carry;
            *word = sum as u64;
            carry = sum >> 64;
        }
        (Self(out), carry as u64)
    """)
    require("sub_with_borrow", """
        let mut out = [0; N];
        let mut borrow = 0u128;
        for (i, word) in out.iter_mut().enumerate() {
            let difference = (1u128 << 64) + u128::from(self.0[i]) - u128::from(other.0[i]) - borrow;
            *word = difference as u64;
            borrow = 1 - (difference >> 64);
        }
        (Self(out), borrow as u64)
    """)
    require("add", """
        let (sum, carry) = a.add_with_carry(b);
        let (reduced, borrow) = sum.sub_with_borrow(self.modulus);
        let subtract = Choice::from((carry | (borrow ^ 1)) as u8);
        Uint::conditional_select(&sum, &reduced, subtract)
    """)
    require("sub", """
        let (difference, borrow) = a.sub_with_borrow(b);
        let (restored, _) = difference.add_with_carry(self.modulus);
        Uint::conditional_select(&difference, &restored, Choice::from(borrow as u8))
    """)
    require("to_mont", """
        if self.mersenne {
            let mut high = Uint::ZERO;
            high.0[0] = a.0[N - 1] >> 9;
            a.0[N - 1] &= 0x1ff;
            return self.add(a, high);
        }
        self.mul(a, self.radix_squared)
    """)
    require("from_mont", """
        if self.mersenne {
            a
        } else {
            self.mul(a, Uint::ONE)
        }
    """)
    require("window", """
        let limb = start / 64;
        let shift = start % 64;
        let mut value = self.0[limb] >> shift;
        if shift + width > 64 && limb + 1 < N {
            value |= self.0[limb + 1] << (64 - shift);
        }
        (value & ((1 << width) - 1)) as u8
    """)
    require("pow_public", """
        let Some((limb, word)) = exponent .0 .iter() .enumerate() .rev() .find(|(_, word)| **word != 0) else {
            return self.to_mont(Uint::ONE);
        };
        let top_bit = limb * 64 + (63 - word.leading_zeros() as usize);
        if exponent.0.iter().map(|word| word.count_ones()).sum::<u32>() == 1 {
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
    """)
    require("invert", """
        let mut two = [0; N];
        two[0] = DIGIT;
        let exponent = self.modulus.sub_with_borrow(Uint(two)).0;
        self.pow_public(a, exponent)
    """.replace("DIGIT", digit))
    require("reduce_mersenne", """
        let mut low = Uint::ZERO;
        low.0.copy_from_slice(&product[..N]);
        low.0[N - 1] &= MASK;
        let high = Uint(core::array::from_fn(|i| {
            (product[i + N - 1] >> RIGHT) | (product[i + N] << LEFT)
        }));
        self.add(low, high)
    """.replace("MASK", mask).replace("RIGHT", right).replace("LEFT", left))
    require("p521_field", """
        let mut limb = 0;
        while limb < 8 {
            assert!(modulus.0[limb] == u64::MAX);
            limb += 1;
        }
        assert!(modulus.0[8] == 0x1ff);
        Self {
            modulus, low_inverse: 0, radix_squared: Uint::ONE, mersenne: true,
        }
    """)
    return f"def inverseSub : Nat := {digit}\ndef foldWhen : Bool := {str(not route).lower()}"

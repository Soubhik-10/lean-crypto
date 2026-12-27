"""ECDSA point call sites and untrusted witnesses for the fixed-base tables."""
import re


def body(source, method):
    pattern = r"^((?:    )?)(?:pub(?:\(crate\))? )?(?:const )?fn " + method + r"\b[^{]+\{(.*?)^\1\}"
    (_, code), = re.findall(pattern, source, re.S | re.M)
    return re.sub(r"//[^\n]*", "", code).split()


def require(source, method, expected):
    if body(source, method) != expected.split():
        raise ValueError("unexpected ECDSA operation: " + method)


def table_bindings(point, arith, claims=None):
    """Match the table operations. The limb and nonce checks cover window and verify_digest."""
    require(point, "new", """
        let mut i = 0;
        while i < points.len() {
            points[i].0 = field.encode_constant(points[i].0);
            points[i].1 = field.encode_constant(points[i].1);
            i += 1;
        }
        Self {
            points,
            one: field.encode_constant(Uint::ONE),
        }
    """)
    require(point, "select", """
        use subtle::ConstantTimeEq;
        let mut selected = Point::identity();
        for (index, (x, y)) in self.points.iter().enumerate() {
            let take = digit.ct_eq(&(index as u8 + 1));
            selected.x.conditional_assign(x, take);
            selected.y.conditional_assign(y, take);
        }
        selected.z.conditional_assign(&self.one, !digit.ct_eq(&0));
        selected
    """)
    require(arith, "encode_constant", """
        if self.mersenne {
            value
        } else {
            Self::shift_constant(value, self.modulus, N * 64)
        }
    """)
    require(point, "conditional_select", """
        Self {
            x: Uint::conditional_select(&a.x, &b.x, choice),
            y: Uint::conditional_select(&a.y, &b.y, choice),
            z: Uint::conditional_select(&a.z, &b.z, choice),
        }
    """)
    require(point, "identity", """
        Self {
            x: Uint::ZERO,
            y: Uint::ZERO,
            z: Uint::ZERO,
        }
    """)
    require(point, "generator", """
        let (x, y) = self.table.points[0];
        Point {
            x,
            y,
            z: self.table.one,
        }
    """)
    require(point, "mul_generator", """
        let rows = self.bits.div_ceil(3);
        let mut result = Point::identity();
        for row in (0..rows).rev() {
            let doubled = result.double(self);
            result.zeroize();
            result = doubled;
            let digit =
                scalar.bit(row) | (scalar.bit(row + rows) << 1) | (scalar.bit(row + 2 * rows) << 2);
            let mut selected = self.table.select(digit);
            let sum = result.add(&selected, self);
            result.zeroize();
            selected.zeroize();
            result = sum;
        }
        scalar.zeroize();
        result
    """)
    require(point, "add", """
        let (mut result, same_x, same_y) = self.add_distinct(other, curve);
        let doubled = self.double(curve);
        result = Self::conditional_select(&result, &doubled, same_x & same_y);
        result = Self::conditional_select(&result, &Self::identity(), same_x & !same_y);
        result = Self::conditional_select(&result, other, self.z.ct_eq(&Uint::ZERO));
        Self::conditional_select(&result, self, other.z.ct_eq(&Uint::ZERO))
    """)
    require(point, "add_public", """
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
    """)
    require(point, "odd_multiples", """
        let double = self.double(curve);
        let mut multiples = [*self; 8];
        for digit in 1..multiples.len() {
            multiples[digit] = multiples[digit - 1].add_public(&double, curve);
        }
        multiples
    """)
    first = """
        if self.z == Uint::ZERO {
            return false;
        }
        let f = &curve.field;
        let z_squared = f.square(self.z);
        if self.x == f.mul(f.to_mont(r), z_squared) {
            return true;
        }
    """
    second = """
        let (alternate, carry) = r.add_with_carry(curve.order.modulus);
        carry == 0
            && bool::from(alternate.ct_lt(&f.modulus))
            && self.x == f.mul(f.to_mont(alternate), z_squared)
    """
    alternate = body(point, "has_signature_x") != (first + "false").split()
    if alternate:
        require(point, "has_signature_x", first + second)
    require(arith, "bit", """
        ((self.0[index / 64] >> (index % 64)) & 1) as u8
    """)
    require(arith, "odd_window", """
        let mut bottom = top.saturating_sub(3);
        while self.bit(bottom) == 0 {
            bottom += 1;
        }
        (
            bottom,
            usize::from(self.window(bottom, top - bottom + 1) / 2),
        )
    """)
    if claims is not None and alternate:
        claims.add(("ecdsa/src/point.rs", "has_signature_x", "Ecdsa.Tables.hasX_iff"))
        claims.add(("ecdsa/src/arithmetic.rs", "bit", "Ecdsa.Tables.bit_eq"))
        claims.add(("ecdsa/src/arithmetic.rs", "odd_window", "Ecdsa.Tables.odd_index"))
    return "def alternate : Bool := " + str(alternate).lower()


# Match the full ordered array, including expression syntax and the first pair.
PAIR = r'\(\s*uint\(\s*"([0-9A-F]+)",\s*\),\s*uint\(\s*"([0-9A-F]+)",\s*\),\s*\),'


def table(params, limbs):
    header = f"const GENERATOR_COMB: [(Uint<{limbs}>, Uint<{limbs}>); 7] = ["
    array = params.split(header, 1)[1].split("];", 1)[0]
    if not re.fullmatch(r"\s*\(GENERATOR_X, GENERATOR_Y\),\s*(?:" + PAIR + r"\s*){6}", array):
        raise ValueError("unexpected ECDSA comb entries")
    pairs = ["(GENERATOR_X, GENERATOR_Y)", *(f"(0x{x},0x{y})" for x, y in re.findall(PAIR, array))]
    return "\n".join(f"def entry{i} : Nat × Nat := {xy}" for i, xy in enumerate(pairs, 1))


def witnesses(sources):
    """Lean checks all tangent and chord equations against the extracted table."""
    out = ["import Std", "namespace Ecdsa.Witness"]
    for name in ("p384", "p521"):
        params = sources["constants/" + name + ".rs"]

        def number(key):
            value, = re.findall(rf'const {key}: Uint<\d> = uint\(\s*"([A-F0-9]+)"', params)
            return int(value, 16)

        p = number("FIELD_PRIME")
        a = (number("GENERATOR_X"), number("GENERATOR_Y"))
        out.append("namespace " + name.upper())

        def column(u, index):
            steps = []
            x, y = u
            for _ in range((int(name[1:]) + 2) // 3):
                s = (3*x*x - 3) * pow(2*y, -1, p) % p
                z = (s*s - 2*x) % p
                x, y = z, (s*(x - z) - y) % p
                steps.append(f"(({x},{y}),{s})")
            out.append(f"def col{index} : List ((Nat × Nat) × Nat) := [\n  " +
                       ",\n  ".join(steps) + "]")
            return x, y

        def slope(u, v):
            return (v[1]-u[1]) * pow(v[0]-u[0], -1, p) % p

        b = column(a, 1)
        d = column(b, 2)
        s = slope(a, b)
        z = (s*s - a[0] - b[0]) % p
        c = (z, (s*(a[0]-z)-a[1]) % p)
        out.append(f"def slopes : Nat × Nat × Nat × Nat := {(s, slope(a,d), slope(b,d), slope(c,d))}")
        out.append("end " + name.upper())
    return "\n".join([*out, "end Ecdsa.Witness", ""])

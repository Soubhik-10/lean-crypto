#!/usr/bin/env python3
"""Check the ECDSA source contracts with the pinned Lean toolchain."""
import ast
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib

from ecdsa_limbs import arithmetic_bindings
from ecdsa_points import PAIR, require, table, table_bindings, witnesses
from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject

PINS = {
    "p521.rs": "15de31fe9e9ea248f36dec033b0ea4cf93de1eb51922be78187fe56dfd6e1d76",
    "constants/p521.rs": "6dde9fc8c327f8232ae3ec5b3524abb91808252b3e294e440b6ab8b28e36ab25",
    "api.rs": "f1a4fb34dd128227ec668ec3e8319ebe1987db2f0db833d5588d9902b9c1a428",
    "point.rs": "fdbeaf31e2643771927d708de0918a1a80b2f504c5ea519fec559128f4b5e337",
    "arithmetic.rs": "bf12d43491ef168e2e87aa24b980c9d71501b920372f258d9b898223764f0cf0",
    "p384.rs": "4c775141aeaaced76fb7b95808283c29f688a2c2377c90d9b419c5047a7ae64e",
    "constants/p384.rs": "d7b6b7657a0521b124ea62fbb815bdbaa2e353046d9d5a62ebcdaad75293a260",
}


# The external library equations in Ecdsa.Nonce describe these versions.
NONCE_DEPS = {"rfc6979": "0.6.0", "hmac": "0.13.0", "sha2": "0.11.3", "crypto-bigint": "0.7.12"}

# The facade independently rebuilds this chain from the same inputs.
SHARED = ("Montgomery", "Common", "Point", "Der", "Window", "Indexed", "Reduction",
          "Power", "Tables", "CombTable", "Verdict")
PUBLIC = ("Sec1", "P521", "Prehash", "Conversion", "Nonce", "Signing", "P384Arithmetic",
          "P521Arithmetic", "PointCurves", "Interpretation", "Public")


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def one(pattern, text):
    result, = re.findall(pattern, text, flags=re.S)
    return result


def nonce_bindings(api, point, claims=None):
    """Recognize both retry loops and lower the arguments supplied to KGenerator."""
    def require(method, expected, source=api, *, lemma=None):
        _, body = one(r"(?m)^( *)(?:pub(?:\(crate\))? )?fn " + method + r"\b[^{]+\{(.*?)^\1\}", source)
        if body.split() != expected.split():
            raise ValueError("unexpected nonce operation: " + method)
        if claims is not None and lemma:
            # Resolve names shared by free functions and different macro impls.
            file = "point" if method in ("affine_x", "to_affine", "affine_with") else "api"
            prefix = api[:api.index(source)] if file == "api" else ""
            position = len(re.findall(r"\bfn " + method + r"\b", prefix)) + 1
            ident = method if position == 1 else f"{method}#{position}"
            witness = lemma if "." in lemma else "Nonce." + lemma
            claims.add((f"ecdsa/src/{file}.rs", ident, "Ecdsa." + witness))

    require("random_scalar", """
        loop {
            let mut bytes = [0u8; 72];
            rng.fill_bytes(&mut bytes[..curve.bytes]);
            bytes[0] &= 0xff >> (curve.bytes * 8 - curve.bits);
            let candidate = Secret(Uint::from_be_bytes(&bytes[..curve.bytes]));
            bytes.zeroize();
            if valid_scalar(&candidate.0, curve) { return candidate; }
        }
    """, lemma="Signing.high_mask")
    require("key_gen", """
        SigningKey::from_scalar(api::random_scalar(&CURVE, rng))
            .expect("nonzero scalar on a prime-order curve")
    """, lemma="Signing.generated")
    require("from_scalar", """
        let mut point = CURVE.mul_generator(scalar.0);
        let affine = point.to_affine(&CURVE);
        point.zeroize();
        let (x, y) = affine.ok_or_else(Error::new)?;
        let point = CURVE.point_from_affine(x, y).ok_or_else(Error::new)?;
        Ok(Self { scalar, public: VerifyingKey { point, x, y }, })
    """, lemma="Signing.constructed")
    require("from_slice", """
        if bytes.len() != SECRET_KEY_BYTES { return Err(Error::new()); }
        let scalar = Secret(Uint::from_be_bytes(bytes));
        if !api::valid_scalar(&scalar.0, &CURVE) { return Err(Error::new()); }
        Self::from_scalar(scalar)
    """, api.split("impl SigningKey {", 1)[1], lemma="Signing.import_iff")
    require("as_bytes", "&self.bytes[..self.len]",
            api.split("impl EncodedPoint {", 1)[1].split("impl AsRef", 1)[0])
    require("affine_x", "self.affine_with(curve, |x, _, _| x)", point, lemma="Signing.projection")
    require("to_affine", """
        self.affine_with(curve, |x, inverse, inverse_squared| {
            let f = &curve.field;
            let y = f.from_mont(f.mul(f.mul(self.y, inverse_squared), inverse));
            (x, y)
        })
    """, point, lemma="Signing.coordinates")
    require("affine_with", """
        let f = &curve.field;
        let inverse = f.invert(self.z);
        let inverse_squared = f.square(inverse);
        let x = f.from_mont(f.mul(self.x, inverse_squared));
        let result = finish(x, inverse, inverse_squared);
        if bool::from(self.z.ct_eq(&Uint::ZERO)) { None } else { Some(result) }
    """, re.sub(r"//[^\n]*", "", point), lemma="Signing.coordinates")
    require("valid_scalar", "bool::from(!x.ct_eq(&Uint::ZERO) & x.ct_lt(&curve.order.modulus))",
            lemma="Conversion.valid_eq")
    require("reduce_once", """
        let mut reduced = Uint::ZERO;
        let mut borrow = false;
        for i in 0..N {
            let (limb, b1) = x.0[i].overflowing_sub(modulus.0[i]);
            let (limb, b2) = limb.overflowing_sub(u64::from(borrow));
            reduced.0[i] = limb;
            borrow = b1 | b2;
        }
        Uint::conditional_select(&reduced, &x, subtle::Choice::from(u8::from(borrow)))
    """, lemma="Conversion.reduce_eq")
    require("digest_scalar", """
        let digest = &digest[..digest.len().min(curve.bytes)];
        let mut value: Uint<N> = Uint::from_be_bytes(digest);
        let shift = (digest.len() * 8).saturating_sub(curve.bits);
        if shift != 0 {
            let mut high = 0;
            for limb in value.0.iter_mut().rev() {
                let low = *limb << (64 - shift);
                *limb = (*limb >> shift) | high;
                high = low;
            }
        }
        reduce_once(value, curve.order.modulus)
    """, lemma="Trait.scalar_eq")
    require("sign_digest", """
        let order = &curve.order;
        let e = Secret(order.to_mont(digest_scalar(curve, digest)));
        let d = Secret(order.to_mont(private.0));
        loop {
            let nonce = next_nonce();
            let mut point = curve.mul_generator(nonce.0);
            let affine = point.affine_x(curve);
            point.zeroize();
            let x = affine.ok_or_else(Error::new)?;
            let r = reduce_once(x, order.modulus);
            let inverse = Secret(order.invert(order.to_mont(nonce.0)));
            let product = Secret(order.mul(order.to_mont(r), d.0));
            let sum = Secret(order.add(e.0, product.0));
            let s = order.from_mont(order.mul(inverse.0, sum.0));
            if bool::from(!r.ct_eq(&Uint::ZERO) & !s.ct_eq(&Uint::ZERO)) { return Ok((r, s)); }
        }
    """, lemma="sign_step")
    require("verify_digest", """
        let order = &curve.order;
        let inverse = order.invert(order.to_mont(s));
        let e = order.to_mont(digest_scalar(curve, digest));
        let u = order.from_mont(order.mul(e, inverse));
        let v = order.from_mont(order.mul(order.to_mont(r), inverse));
        curve .generator() .mul_add_public(u, point, v, curve) .has_signature_x(r, curve)
    """, lemma="Public.Curve.native_iff")
    require("to_bytes", """
        let mut bytes = [0; SECRET_KEY_BYTES];
        self.scalar.0.write_be_bytes(&mut bytes);
        bytes
    """, api.split("impl SigningKey {", 1)[1], lemma="arguments")
    wrappers, verifier = api.split("impl signature::Verifier<Signature>", 1)
    guards = """
        let Ok(signature) = Signature::from_slice(signature) else { return false; };
        let Ok(key) = VerifyingKey::from_sec1_bytes(public_key) else { return false; };
    """
    require("verify", guards + "signature::Verifier::verify(&key, message, &signature).is_ok()",
            wrappers, lemma="Public.Curve.verdict")
    require("verify_prehash", guards + """
        signature::hazmat::PrehashVerifier::verify_prehash(&key, digest, &signature).is_ok()
    """, wrappers, lemma="Public.Curve.verdict")
    require("verify", """
        signature::hazmat::PrehashVerifier::verify_prehash( self, &<$hash>::digest(message), signature, )
    """, verifier, lemma="Public.digest_eq")
    require("verify_prehash", """
        if digest.is_empty() { return Err(Error::new()); }
        let r = Uint::from_be_bytes(&signature.0[..SECRET_KEY_BYTES]);
        let s = Uint::from_be_bytes(&signature.0[SECRET_KEY_BYTES..]);
        if api::verify_digest(&CURVE, &self.point, digest, r, s) {
            Ok(())
        } else { Err(Error::new()) }
    """, api.split("impl signature::hazmat::PrehashVerifier", 1)[1], lemma="Trait.verdict")
    require("sign_prehash", "key.sign_prehash_with_rng(rng, digest)", lemma="fixed_sign")
    require("try_sign_with_rng", "self.sign_prehash_with_rng(rng, &<$hash>::digest(message))", lemma="message_sign")
    require("valid_prehash_len", "(1..=(u32::MAX / 8) as usize).contains(&len)", lemma="guards")
    args = one(r"KGenerator::<\$hash, _>::new\((.*?),\s*\);", api)
    require("sign_prehash_with_rng", """
        if !api::valid_prehash_len(digest.len()) { return Err(Error::new()); }
        let mut entropy = Zeroizing::new([0; SECRET_KEY_BYTES]);
        rng.try_fill_bytes(entropy.as_mut()) .map_err(|_| Error::new())?;
        let private = Zeroizing::new(self.to_bytes());
        let mut order_bytes = [0; $nonce_bytes];
        CURVE.order.modulus.write_be_bytes(&mut order_bytes);
        let order = <$nonce_uint>::from_be_slice(&order_bytes);
        let mut nonces = rfc6979::KGenerator::<$hash, _>::new( ARGS, );
        let mut nonce_bytes = Zeroizing::new([0; SECRET_KEY_BYTES]);
        let (r, s) = api::sign_digest(&CURVE, &self.scalar, digest, || {
            nonces.fill_next_k(nonce_bytes.as_mut());
            Secret(Uint::from_be_bytes(nonce_bytes.as_ref()))
        })?;
        let mut raw = [0; SIGNATURE_BYTES];
        r.write_be_bytes(&mut raw[..SECRET_KEY_BYTES]);
        s.write_be_bytes(&mut raw[SECRET_KEY_BYTES..]);
        Ok(Signature(raw))
    """.replace("ARGS", args.strip()), lemma="Trait.sign_eq")
    fields = {"private.as_ref()": "secret", "digest": "input", "entropy.as_ref()": "_entropy",
              "&order": "modulus", "&[]": "[]"}
    values = [fields[arg.strip()] for arg in args.split(",")]
    return ("def generatorArgs (secret input _entropy modulus : List UInt8) :\n"
            "    List UInt8 × List UInt8 × List UInt8 × List UInt8 := ("
            + ", ".join(values) + ")")


def calls(source, claims=None):
    # Group the duplicate names by their receiver. Parse only the reviewed macro.
    macro = source.split("macro_rules! curve_api {", 1)[1]
    methods = re.findall(r"^( +)(?:pub )?fn (\w+)[^{]*\{(.*?)^\1\}", macro, re.S | re.M)

    def matched(name, test, lemma, error):
        candidates = [" ".join(b.split()) for _, n, b in methods if n == name]
        matches = [(i, b) for i, b in enumerate(candidates, 1) if test(b)]
        if len(matches) != 1:
            raise ValueError(error + name)
        (position, body), = matches
        if claims is not None:
            ident = name if position == 1 else f"{name}#{position}"
            claims.add(("ecdsa/src/api.rs", ident, "Ecdsa." + lemma))
        return body

    # Match the SEC1 wrappers, DER reader calls, right-aligned copies and scalar checks.
    for method, expected in {
        "from_sec1_bytes": """
            let (point, x, y) = api::decode_point(&CURVE, bytes).ok_or_else(Error::new)?;
            Ok(Self { point, x, y })
        """,
        "to_sec1_point": """
            let mut result = EncodedPoint { bytes: [0; PUBLIC_KEY_BYTES], len: PUBLIC_KEY_BYTES, };
            self.x .write_be_bytes(&mut result.bytes[1..1 + SECRET_KEY_BYTES]);
            if compressed {
                result.bytes[0] = 2 | (self.y.0[0] as u8 & 1);
                result.len = 1 + SECRET_KEY_BYTES;
            } else {
                result.bytes[0] = 4;
                self.y .write_be_bytes(&mut result.bytes[1 + SECRET_KEY_BYTES..]);
            }
            result
        """,
        "from_der": """
            let decode = || -> Result<_, der::Error> {
                let mut reader = SliceReader::new(bytes)?;
                let (r, s) = reader.sequence(|reader| {
                    Ok::<_, der::Error>(( reader.decode::<UintRef<'_>>()?, reader.decode::<UintRef<'_>>()?, ))
                })?;
                reader.finish()?;
                Ok((r.as_bytes(), s.as_bytes()))
            };
            let (r, s) = decode().map_err(|_| Error::new())?;
            if r.len() > SECRET_KEY_BYTES || s.len() > SECRET_KEY_BYTES { return Err(Error::new()); }
            let mut raw = [0; SIGNATURE_BYTES];
            raw[SECRET_KEY_BYTES - r.len()..SECRET_KEY_BYTES].copy_from_slice(r);
            raw[SIGNATURE_BYTES - s.len()..].copy_from_slice(s);
            Self::from_slice(&raw)
        """,
        "from_slice": """
            let bytes: [u8; SIGNATURE_BYTES] = bytes.try_into().map_err(|_| Error::new())?;
            let r = Uint::from_be_bytes(&bytes[..SECRET_KEY_BYTES]);
            let s = Uint::from_be_bytes(&bytes[SECRET_KEY_BYTES..]);
            if !api::valid_scalar(&r, &CURVE) || !api::valid_scalar(&s, &CURVE) { return Err(Error::new()); }
            Ok(Self(bytes))
        """,
        "to_der": "api::DerSignature::new(&self.0[..SECRET_KEY_BYTES], &self.0[SECRET_KEY_BYTES..])",
    }.items():
        lemma = {"from_sec1_bytes": "Wire.sec1_iff", "to_sec1_point": "Wire.sec1_roundtrip",
                 "from_der": "Wire.der_iff", "from_slice": "raw_accept", "to_der": "Wire.signature_iff"}[method]
        matched(method, lambda body: body == " ".join(expected.split()), lemma, "unexpected wire wrapper: ")
    routes = []
    for name, token in (("sign", "key.try_sign_with_rng(rng, message)"),
                        ("try_sign_with_rng", "self.sign_prehash_with_rng(rng, &<$hash>::digest(message))"),
                        ("sign_prehash", "key.sign_prehash_with_rng(rng, digest)"),
                        ("verify", "signature::Verifier::verify(&key, message, &signature).is_ok()"),
                        ("verify", "self, &<$hash>::digest(message), signature,"),
                        ("verify_prehash", "verify_prehash(&key, digest, &signature).is_ok()"),
                        ("verify_prehash", "api::verify_digest(&CURVE, &self.point, digest, r, s)"),
                        ("sign_prehash_with_rng", "api::sign_digest(&CURVE, &self.scalar, digest,")):
        body = matched(name, lambda body: token in body, "P384.source", "unexpected digest route: ")
        routes.append(body.count("::digest("))
    if source.count("rng.fill_bytes(") != 1:
        raise ValueError("unexpected key-generation draw")
    return routes


def wire_bindings(api, point):
    """Recognize the full point and DER methods, including both parity tests."""
    require(api, "decode_point", """
        match encoded.first().copied()? {
            4 if encoded.len() == 1 + 2 * curve.bytes => {
                let x = Uint::from_be_bytes(&encoded[1..1 + curve.bytes]);
                let y = Uint::from_be_bytes(&encoded[1 + curve.bytes..]);
                Some((curve.point_from_affine(x, y)?, x, y))
            }
            prefix @ (2 | 3) if encoded.len() == 1 + curve.bytes => {
                let x = Uint::from_be_bytes(&encoded[1..]);
                let (point, y) = curve.decompress(x, prefix & 1)?;
                Some((point, x, y))
            }
            _ => None,
        }
    """)
    writer = api.split("impl DerSignature {", 1)[1].split("impl AsRef", 1)[0]
    require(writer, "new", """
        let r = UintRef::new(r).expect("bounded ECDSA integer");
        let s = UintRef::new(s).expect("bounded ECDSA integer");
        let content_len = (r.encoded_len().expect("bounded ECDSA integer")
            + s.encoded_len().expect("bounded ECDSA integer")) .expect("bounded ECDSA sequence");
        let mut bytes = [0; 141];
        let mut writer = SliceWriter::new(&mut bytes);
        writer .sequence(content_len, |writer| { r.encode(writer)?; s.encode(writer) })
            .expect("buffer fits either ECDSA curve");
        let len = writer.finish().expect("complete DER signature").len();
        Self { bytes, len }
    """)
    require(writer, "as_bytes", "&self.bytes[..self.len]")
    require(point, "point_from_affine", """
        let f = &self.field;
        if !bool::from(x.ct_lt(&f.modulus) & y.ct_lt(&f.modulus)) { return None; }
        let x = f.to_mont(x);
        let y = f.to_mont(y);
        if !bool::from(f.square(y).ct_eq(&self.rhs(x))) { return None; }
        Some(Point { x, y, z: f.to_mont(Uint::ONE), })
    """)
    require(point, "rhs", """
        let f = &self.field;
        let three_x = f.add(f.add(x, x), x);
        f.add(f.sub(f.mul(f.square(x), x), three_x), f.to_mont(self.b))
    """)
    require(point, "sqrt_exponent", """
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
    """)
    choice = one(r"if canonical_y.bit\(0\) (!=|==) parity \{\s+canonical_y =", point)
    require(point, "decompress", """
        let f = &self.field;
        if !bool::from(x.ct_lt(&f.modulus)) { return None; }
        let x = f.to_mont(x);
        let rhs = self.rhs(x);
        let mut y = f.pow_public(rhs, sqrt_exponent(f.modulus));
        if !bool::from(f.square(y).ct_eq(&rhs)) { return None; }
        let mut canonical_y = f.from_mont(y);
        if canonical_y.bit(0) CHOICE parity {
            canonical_y = f.sub(Uint::ZERO, canonical_y);
            y = f.sub(Uint::ZERO, y);
            if canonical_y.bit(0) != parity { return None; }
        }
        let point = Point { x, y, z: f.to_mont(Uint::ONE), };
        Some((point, canonical_y))
    """.replace("CHOICE", choice))
    return "def negateOnMismatch : Bool := " + str(choice == "!=").lower()


def point_formulas(point, claims=None):
    """Translate once for both the indexed operations and the ring identities."""
    result = ["variable {F : Type} [Lean.Grind.CommRing F]"]
    for method, inputs, output, stop in [
        ("double", "X Y Z", "x, y, z",
         "let result = Self { x, y, z };\n"
         "        Self::conditional_select(&result, &Self::identity(), z.ct_eq(&Uint::ZERO))"),
        ("add_distinct", "X Y Z U V W", "x, y, z, h, r",
         "(Self { x, y, z }, h.ct_eq(&Uint::ZERO), r.ct_eq(&Uint::ZERO))"),
    ]:
        source = one(r"fn " + method + r"\([^{]+\{\s*let f = &curve\.field;\s*(.*?)\s*" +
                     re.escape(stop) + r"\s*\}", point)
        args = dict(zip(("self.x", "self.y", "self.z", "other.x", "other.y", "other.z"), inputs.split()))

        def term(node):
            if isinstance(node, (ast.Name, ast.Attribute)):
                return args[ast.unparse(node)]
            if not isinstance(node, ast.Call) or node.keywords:
                raise ValueError("unsupported point operation")
            op = ast.unparse(node.func)
            if op == "f.square":
                a, = node.args
                return f"(sq {term(a)})"
            a, b = node.args
            op = {"f.mul": "mul", "f.add": "add", "f.sub": "sub"}[op]
            return f"({op} {term(a)} {term(b)})"

        result.append(f"def {method}With (add sub mul : F → F → F) (sq : F → F) ({inputs} : F) :=")
        for line in source.splitlines():
            name, expr = one(r"^\s*let (\w+) = (.*);$", line)
            value = term(ast.parse(expr, mode="eval").body)
            args[name] = name
            result.append(f"  let {name} := {value}")
        result.append(f"  ({output})")
        result.append(f"def {method} ({inputs} : F) :=")
        result.append(f"  {method}With (· + ·) (· - ·) (· * ·) (· ^ 2) {inputs}")
        if claims is not None:
            lemma = "double_affine" if method == "double" else "add_affine"
            claims.add(("ecdsa/src/point.rs", method, "Ecdsa." + lemma))
    return result


def translate(src, claims=None):
    api, arith, point = (src[name + ".rs"] for name in ("api", "arithmetic", "point"))
    generator = nonce_bindings(api, point, claims)
    routes = calls(api, claims)
    carry = one(r"take\(2 \* N \+ (\d+)\)", arith)
    top = one(r"Choice::from\(\(product\[2 \* N\] \| \(borrow \^ (\d+)\)\)", arith)
    for operation in ("return self.reduce_mersenne(product)", "self.add(low, high)",
                      "(0..top_bit).fold(a, |value, _| self.square(value))", "carry = word >> 64",
                      "borrow = 1 - (difference >> 64)", "let factor = product[i].wrapping_mul(self.low_inverse)"):
        if operation not in " ".join(arith.split()):
            raise ValueError("unsupported operation: " + operation)
    out = ["import Std", "namespace Ecdsa.Rust", *point_formulas(point, claims), wire_bindings(api, point),
           f"def routes : List Nat := {routes}",
           f"def carryWords : Nat := {carry}", f"def borrowXor : Nat := {top}"]
    out.append(generator)
    # Check the complete public schedule, leaving the scalar order to Lean.
    schedule = one(r"fn mul_add_public\([^{]+\{(.*?)\n    \}", point)
    schedule = " ".join(re.sub(r"//[^\n]*", "", schedule).split())
    first, second = one(r"scalar\) in \[&([ab]), &([ab])\]", schedule)
    if schedule != (
        "let tables = [self.odd_multiples(curve), other.odd_multiples(curve)]; "
        "let mut pending = [(curve.bits, 0); 2]; let mut result = Self::identity(); "
        "for bit in (0..curve.bits).rev() { result = result.double(curve); "
        f"for (index, scalar) in [&{first}, &{second}].into_iter().enumerate() {{ "
        "let next = &mut pending[index]; if bit < next.0 && scalar.bit(bit) != 0 { "
        "*next = scalar.odd_window(bit); } if bit == next.0 { "
        "result = result.add_public(&tables[index][next.1], curve); } } } result"
    ):
        raise ValueError("unexpected public double-scalar schedule")
    out.append(table_bindings(point, arith, claims))
    out.append(f"def publicOrder : Bool := {str((first, second) == ('a', 'b')).lower()}")
    mask = one(r"low\.0\[N - 1\] &= (0x[0-9a-f]+);", arith)
    right, left = one(r"\(product\[i \+ N - 1\] >> (\d+)\) \| \(product\[i \+ N\] << (\d+)\)", arith)
    out.append(arithmetic_bindings(arith, carry, mask, right, left, claims))
    out += [f"def fieldMask : Nat := {mask}", f"def foldRight : Nat := {right}",
            f"def foldLeft : Nat := {left}"]
    for family in ("p384", "p521"):
        curve, params = src[family + ".rs"], src["constants/" + family + ".rs"]
        if not all(term in curve for term in (
                "params::FIELD_PRIME", "field: FIELD", "order: Modulus::new(params::SCALAR_ORDER)",
                "GeneratorTable::new(&FIELD, params::GENERATOR_COMB)", "table: &GENERATOR_TABLE",
                "b: params::CURVE_B", "bytes: SECRET_KEY_BYTES")):
            raise ValueError("unexpected wire parameters for " + family)
        if family == "p521" and "Modulus::p521_field(params::FIELD_PRIME)" not in curve:
            raise ValueError("unexpected P-521 field constructor")
        out.append("namespace " + family.upper())
        limbs, nonce_bits, nonce_width = one(
            r"curve_api!\((\d+), CurveHash, rfc6979::bigint::U(\d+), (\d+)\)", curve)
        hashes = list(map(int, re.findall(r"sha2::Sha(\d+) as CurveHash;", curve)))
        bits = one(r"bits: (\d+),", curve)
        out += [f"def limbs : Nat := {limbs}", f"def bits : Nat := {bits}",
                f"def hashes : List Nat := {hashes}",
                f"def nonce : Nat × Nat := ({nonce_bits}, {nonce_width})"]
        for name in ("DIGEST_BYTES", "SECRET_KEY_BYTES", "PUBLIC_KEY_BYTES", "SIGNATURE_BYTES"):
            out.append(f"def {name} : Nat := " + one(rf"const {name}: usize = (\d+);", curve))
        for name in ("FIELD_PRIME", "SCALAR_ORDER", "CURVE_B", "GENERATOR_X", "GENERATOR_Y"):
            value = one(rf'const {name}: Uint<{limbs}> = uint\(\s*"([A-F0-9]+)"', params)
            out.append(f"def {name} : Nat := 0x{value}")
        out.append(table(params, limbs))
        out.append("end " + family.upper())
    return "\n".join([*out, "end Ecdsa.Rust", ""])


def checked_sources():
    sources = {name: (ROOT / "crates/ecdsa/src" / name).read_text(encoding="utf-8") for name in PINS}
    if {name: sha(s) for name, s in sources.items()} != PINS:
        raise ValueError("review ECDSA source changes before translating")
    locked = tomllib.loads((ROOT / "Cargo.lock").read_text(encoding="utf-8"))["package"]
    if sorted((p["name"], p["version"]) for p in locked if p["name"] in NONCE_DEPS) != sorted(NONCE_DEPS.items()):
        raise ValueError("review the external ECDSA nonce contracts")
    return sources


def main():
    sources = checked_sources()
    subprocess.run(["lake", "build", "LeanCrypto.Audit", "LeanCrypto.BigEndian",
                    "Adapters.Sha2Compression"], cwd=FORMAL, check=True)
    logs = FORMAL / ".cache/library-evidence" / f"ecdsa-{time.time_ns()}"
    folder = logs / "Ecdsa"
    folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    lean = ["lean", "-DwarningAsError=true"]
    audit = FORMAL / "Ecdsa/Audit.lean"
    rust = folder / "Rust.lean"
    shared = [FORMAL / "Ecdsa" / f"{name}.lean" for name in SHARED]
    curves = [FORMAL / "Ecdsa" / f"{name}.lean" for name in ("P384", *PUBLIC, "Live", "LiveTables")]
    jacobian = FORMAL / "Ecdsa/Jacobian.lean"
    modules = [*shared, jacobian, *curves]
    references = [FORMAL / "LeanCrypto/Bytes.lean", FORMAL / "LeanCrypto/BigEndian.lean",
                  FORMAL / "Adapters/Sha2.lean", FORMAL / "Adapters/Sha2Compression.lean"]
    for path in [audit, *modules, *references]:
        check_proof(path, path.read_bytes())

    def compile_module(path, root):
        subprocess.run([*lean, "-R", root, "-o", folder / path.with_suffix(".olean").name, path],
                       cwd=FORMAL, env=env, check=True)

    for path in shared:
        compile_module(path, FORMAL)
    # Move construction into the nonce closure to model resetting state on every retry.
    setup = one(r"(let mut nonces = rfc6979::.*?;\s+)", sources["api.rs"])
    closure = one(r"(let mut nonce_bytes = Zeroizing::.*?\|\| \{\s+)", sources["api.rs"])
    guard, draw = one(r"(if !api::valid_prehash_len.*?\}\s+)(let mut entropy = Zeroizing::.*?\?;\s+)", sources["api.rs"])
    wrapper = one(r"(pub fn verify_prehash\(.*?\n        \})", sources["api.rs"])
    before_sig, between, after_key = wrapper.split("return false;")
    witness = folder / "Witness.lean"
    witness.write_text(witnesses(sources), encoding="utf-8")
    compile_module(witness, logs)
    params = sources["constants/p384.rs"]
    a, b, *_ = re.finditer(PAIR, params)
    swapped = b.group() + params[a.end():b.start()] + a.group()
    second = one(r"(let \(alternate, carry\) = r\.add_with_carry.*?)(?=\n    \})", sources["point.rs"])
    controls = [
        ("z-update", "point.rs", "f.mul(f.mul(self.z, other.z), h)",
         "f.mul(f.mul(self.z, other.z), r)", "Jacobian"),
        ("exception", "point.rs", "same_x & !same_y", "same_x & same_y", None),
        ("comb", "constants/p384.rs", params[a.start():b.end()], swapped, "PointCurves"),
        ("alternate", "point.rs", second, "false", "PointCurves"),
        ("doubling", "point.rs", "f.add(four_beta, four_beta)",
         "f.add(four_beta, twice_beta)", "Jacobian"),
        ("constant", "constants/p384.rs", "AA87CA22", "AA87CA23", "P384"),
        ("order", "point.rs", "[&a, &b].into_iter()", "[&b, &a].into_iter()", "P521"),
        ("mask", "arithmetic.rs", "low.0[N - 1] &= 0x1ff", "low.0[N - 1] &= 0xff", "P521"),
        ("fold", "arithmetic.rs", "product[i + N] << 55", "product[i + N] << 54", "P521"),
        ("route", "arithmetic.rs", "if self.mersenne {\n            return self.reduce_mersenne",
         "if !self.mersenne {\n            return self.reduce_mersenne", "P521"),
        ("carry", "arithmetic.rs", "take(2 * N + 1)", "take(2 * N + 0)", "P384"),
        ("byte-index", "arithmetic.rs", "bytes.iter().rev().enumerate()", "bytes.iter().enumerate()", None),
        ("write-index", "arithmetic.rs", "self.0[i / 8] >>", "self.0[i / 8] <<", None),
        ("top-limb", "arithmetic.rs", "0..N {\n            difference |=", "0..N - 1 {\n            difference |=", None),
        ("select", "arithmetic.rs", "&a.0[i], &b.0[i], choice", "&b.0[i], &a.0[i], choice", None),
        ("destination", "arithmetic.rs", "skip(i + N)", "skip(i + N + 1)", None),
        ("digit", "arithmetic.rs", "two[0] = 2;", "two[0] = 3;", "P384Arithmetic"),
        ("finish", "api.rs", "reader.finish()?;", "", None),
        ("parity", "point.rs", "canonical_y.bit(0) != parity {\n            canonical_y =",
         "canonical_y.bit(0) == parity {\n            canonical_y =", "Sec1"),
        ("magnitude", "api.rs", "s.len()..].copy_from_slice(s)", "s.len()..].copy_from_slice(r)", None),
        ("wrapper", "api.rs", "key.try_sign_with_rng(rng, message)",
         "key.try_sign_with_rng(rng, &<$hash>::digest(message))", None),
        ("prehash", "api.rs", "key.sign_prehash_with_rng(rng, digest)",
         "key.sign_prehash_with_rng(rng, &<$hash>::digest(digest))", None),
        ("rehash-verify", "api.rs", "verify_prehash(&key, digest, &signature)",
         "verify_prehash(&key, &<$hash>::digest(digest), &signature)", None),
        ("signature-guard", "api.rs", wrapper,
         before_sig + "return true;" + between + "return false;" + after_key, None),
        ("key-guard", "api.rs", wrapper,
         before_sig + "return false;" + between + "return true;" + after_key, None),
        ("reduce-borrow", "api.rs", "borrow = b1 | b2;", "borrow = b2;", None),
        ("prehash-limit", "api.rs", "1..=(u32::MAX / 8) as usize", "1..", None),
        ("early-entropy", "api.rs", guard + draw, draw + guard, None),
        ("scalar-mask", "api.rs", "0xff >> (curve.bytes", "0x7f >> (curve.bytes", None),
        ("inverse-power", "point.rs", "f.mul(self.y, inverse_squared)", "f.mul(self.y, inverse)", None),
        ("component-order", "api.rs", "r.write_be_bytes(&mut raw[..SECRET_KEY_BYTES]);",
         "s.write_be_bytes(&mut raw[..SECRET_KEY_BYTES]);", None),
        ("public-slice", "api.rs", "&self.bytes[..self.len]\n            }", "&self.bytes[1..self.len]\n            }", None),
        ("alternate-x", "point.rs", "f.to_mont(alternate), z_squared", "f.to_mont(r), z_squared", None),
        ("public-encoding", "api.rs", "result.bytes[0] = 4;", "result.bytes[0] = 3;", None),
        ("entropy", "api.rs", "entropy.as_ref(),", "&[],", "Nonce"),
        ("restart", "api.rs", setup + closure, closure + setup, None),
        ("shift", "api.rs", "*limb << (64 - shift)", "*limb << (63 - shift)", None),
    ]
    for name, file, site, edit, module in controls:
        changed = {**sources, file: mutate(sources[file], site, edit)}
        if module is None:
            try:
                translate(changed)
            except ValueError as err:
                loop = {"destination": "reduce_product", "byte-index": "from_be_bytes",
                        "write-index": "write_be_bytes", "top-limb": "ct_eq", "select": "conditional_select"}.get(name)
                if loop and str(err) != "unexpected arithmetic loop: " + loop:
                    raise
                if name == "alternate-x" and str(err) != "unexpected ECDSA operation: has_signature_x":
                    raise
                if name == "exception" and str(err) != "unexpected ECDSA operation: add":
                    raise
                if name in ("finish", "magnitude") and str(err) != "unexpected wire wrapper: from_der":
                    raise
                expected = {"prehash": "sign_prehash", "restart": "sign_prehash_with_rng",
                            "rehash-verify": "verify_prehash", "signature-guard": "verify_prehash",
                            "key-guard": "verify_prehash", "reduce-borrow": "reduce_once",
                            "prehash-limit": "valid_prehash_len", "early-entropy": "sign_prehash_with_rng",
                            "shift": "digest_scalar"}.get(name)
                if expected and str(err) != "unexpected nonce operation: " + expected:
                    raise
                (logs / (name + ".log")).write_text(str(err), encoding="utf-8")
                continue
            raise ValueError("wrapper mutation was accepted")
        rust.write_text(translate(changed), encoding="utf-8")
        compile_module(rust, logs)
        if module == "P384":
            compile_module(jacobian, FORMAL)
        diagnostic = "`grind` failed" if module == "Jacobian" else "is false"
        if module == "Nonce":
            compile_module(FORMAL / "Ecdsa/Prehash.lean", FORMAL)
            diagnostic = "++ entropy"
        reject(FORMAL / "Ecdsa" / (module + ".lean"), diagnostic, logs / (name + ".log"), FORMAL, env)
    claims = set()
    rust.write_text(translate(sources, claims), encoding="utf-8")
    compile_module(rust, logs)
    compile_module(jacobian, FORMAL)
    for path in curves:
        compile_module(path, FORMAL)
    result = subprocess.check_output([*lean, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    audit_controls(audit.read_text(encoding="utf-8"), "Ecdsa", logs, FORMAL, env)
    record_bindings("Ecdsa", claims)
    report = {
        "scope": "ECDSA source contracts with trusted Rust lowering, ASN.1 and field operations",
        "point_assumptions": ["Ecdsa.Public.Curve", "Ecdsa.Tables.Group", "Ecdsa.Tables.Affine",
                              "Ecdsa.Indexed.Prime", "Ecdsa.Live.Laws", "conditional word operations"],
        "wire_assumptions": ["Ecdsa.Wire.Reader", "Ecdsa.Wire.Writer"],
        "both_representatives_assumptions": ["Ecdsa.Public.Curve.Opposites"],
        "rust": PINS, "audit": result.strip(),
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "checked": {p.name: sha(p.read_text(encoding="utf-8"))
                    for p in [Path(__file__), ROOT / "scripts/ecdsa_limbs.py", ROOT / "scripts/ecdsa_points.py",
                              rust, witness, *modules, *references, audit]},
        "nonce_dependencies": NONCE_DEPS,
        "rejected": [name for name, *_ in controls] + ["missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(logs)


if __name__ == "__main__":
    main()

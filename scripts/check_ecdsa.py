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

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, reject

PINS = {
    "p521.rs": "15de31fe9e9ea248f36dec033b0ea4cf93de1eb51922be78187fe56dfd6e1d76",
    "constants/p521.rs": "6dde9fc8c327f8232ae3ec5b3524abb91808252b3e294e440b6ab8b28e36ab25",
    "api.rs": "bf3afa294c55db9003b83b5036d85a7413e06f67e32c7678db2cef42f979132b",
    "point.rs": "0d449b129032f565bdafb9acd9f5736d00850a2de2fcfd9393edc0e0999902b4",
    "arithmetic.rs": "bf12d43491ef168e2e87aa24b980c9d71501b920372f258d9b898223764f0cf0",
    "p384.rs": "4c775141aeaaced76fb7b95808283c29f688a2c2377c90d9b419c5047a7ae64e",
    "constants/p384.rs": "d7b6b7657a0521b124ea62fbb815bdbaa2e353046d9d5a62ebcdaad75293a260",
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def one(pattern, text):
    result, = re.findall(pattern, text, flags=re.S)
    return result


def calls(source):
    # Group the duplicate names by their receiver. Parse only the reviewed macro.
    macro = source.split("macro_rules! curve_api {", 1)[1]
    methods = re.findall(r"^( +)(?:pub )?fn (\w+)[^{]*\{(.*?)^\1\}", macro, re.S | re.M)
    # The ASN.1 reader is external. Match the complete wrapper through the
    # two right-aligned copies and the subsequent raw scalar checks.
    for method, expected in {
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
        if sum(n == method and b.split() == expected.split() for _, n, b in methods) != 1:
            raise ValueError("unexpected signature wrapper: " + method)
    routes = []
    for name, token in (("sign", "key.try_sign_with_rng(rng, message)"),
                        ("try_sign_with_rng", "self.sign_prehash_with_rng(rng, &<$hash>::digest(message))"),
                        ("sign_prehash", "key.sign_prehash_with_rng(rng, digest)"),
                        ("verify", "signature::Verifier::verify(&key, message, &signature).is_ok()"),
                        ("verify", "self, &<$hash>::digest(message), signature,"),
                        ("verify_prehash", "verify_prehash(&key, digest, &signature).is_ok()"),
                        ("verify_prehash", "api::verify_digest(&CURVE, &self.point, digest, r, s)"),
                        ("sign_prehash_with_rng", "api::sign_digest(&CURVE, &self.scalar, digest,")):
        body, = [" ".join(b.split()) for _, n, b in methods if n == name and token in " ".join(b.split())]
        routes.append(body.count("::digest("))
        if "&key," in token:
            if not (body.index("Signature::from_slice(signature)") <
                    body.index("VerifyingKey::from_sec1_bytes(public_key)") < body.index(token)):
                raise ValueError("unexpected verification order")
    sign = one(r"fn sign_prehash_with_rng[^{]*\{(.*?)\n            \}", macro)
    ordered = ["digest.is_empty()", "[0; SECRET_KEY_BYTES]", "rng.try_fill_bytes(entropy.as_mut())",
               "KGenerator::<$hash, _>::new( private.as_ref(), digest, entropy.as_ref(), &order,",
               "api::sign_digest(", "nonces.fill_next_k(nonce_bytes.as_mut())", "Ok(Signature(raw))"]
    positions = [" ".join(sign.split()).index(site) for site in ordered]
    if positions != sorted(positions) or sign.count("rng.try_fill_bytes") != 1:
        raise ValueError("unexpected signing order")
    if source.count("if digest.is_empty()") != 2 or source.count("rng.fill_bytes(") != 1:
        raise ValueError("unexpected digest guard or key-generation draw")
    return routes


def point_formulas(point):
    """Translate the straight-line coordinates before exceptional selection."""
    result = ["variable {F : Type} [Lean.Grind.CommRing F]"]
    for method, inputs, output, stop in [
        ("double", "X Y Z", "x, y, z", "let result = Self { x, y, z };"),
        ("add_distinct", "X Y Z U V W", "x, y, z, h, r",
         "(Self { x, y, z }, h.ct_eq(&Uint::ZERO), r.ct_eq(&Uint::ZERO))"),
    ]:
        source = one(r"fn " + method + r"\([^{]+\{\s*let f = &curve\.field;\s*(.*?)\s*" +
                     re.escape(stop), point)
        args = dict(zip(("self.x", "self.y", "self.z", "other.x", "other.y", "other.z"), inputs.split()))

        def term(node):
            if isinstance(node, (ast.Name, ast.Attribute)):
                return args[ast.unparse(node)]
            if not isinstance(node, ast.Call) or node.keywords:
                raise ValueError("unsupported point operation")
            op = ast.unparse(node.func)
            if op == "f.square":
                a, = node.args
                return f"({term(a)} ^ 2)"
            a, b = node.args
            symbol = {"f.mul": "*", "f.add": "+", "f.sub": "-"}[op]
            return f"({term(a)} {symbol} {term(b)})"

        result.append(f"def {method} ({inputs} : F) :=")
        for line in source.splitlines():
            name, expr = one(r"^\s*let (\w+) = (.*);$", line)
            value = term(ast.parse(expr, mode="eval").body)
            args[name] = name
            result.append(f"  let {name} := {value}")
        result.append(f"  ({output})")
    return result


def translate(src):
    api, arith, point = (src[name + ".rs"] for name in ("api", "arithmetic", "point"))
    routes = calls(api)
    carry = one(r"take\(2 \* N \+ (\d+)\).skip\(i \+ N\)", arith)
    top = one(r"Choice::from\(\(product\[2 \* N\] \| \(borrow \^ (\d+)\)\)", arith)
    for source, operations in (
        (api, ["SigningKey::from_scalar(api::random_scalar(&CURVE, rng))",
               "rng.fill_bytes(&mut bytes[..curve.bytes])", "0xff >> (curve.bytes * 8 - curve.bits)",
               "let nonce = next_nonce();", "let (x, _) = affine.ok_or_else(Error::new)?;",
               "!r.ct_eq(&Uint::ZERO) & !s.ct_eq(&Uint::ZERO)",
               "mul_add_public(u, point, v, curve)", "has_signature_x(r, curve)",
               "if bytes.len() != SECRET_KEY_BYTES", "1 + 2 * curve.bytes", "prefix @ (2 | 3)"]),
        (point, ["f.pow_public(rhs, sqrt_exponent(f.modulus))", "f.square(y).ct_eq(&rhs)",
                 "canonical_y.bit(0) != parity", "self.bits.div_ceil(3)", "for row in (0..rows).rev()", "scalar.odd_window(bit)",
                 "scalar.bit(row) | (scalar.bit(row + rows) << 1) | (scalar.bit(row + 2 * rows) << 2)",
                 "same_x & same_y", "same_x & !same_y", "if self.z == Uint::ZERO", "r.add_with_carry(curve.order.modulus)",
                 "carry == 0 && bool::from(alternate.ct_lt(&f.modulus))"]),
        (arith, ["return self.reduce_mersenne(product)", "self.add(low, high)",
                 "(0..top_bit).fold(a, |value, _| self.square(value))", "carry = word >> 64", "borrow = 1 - (difference >> 64)",
                 "let factor = product[i].wrapping_mul(self.low_inverse)"]),
    ):
        for operation in operations:
            if operation not in " ".join(source.split()):
                raise ValueError("unsupported operation: " + operation)
    out = ["import Std", "namespace Ecdsa.Rust", *point_formulas(point), f"def routes : List Nat := {routes}",
           f"def carryWords : Nat := {carry}", f"def borrowXor : Nat := {top}"]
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
    out.append(f"def publicOrder : Bool := {str((first, second) == ('a', 'b')).lower()}")
    mask = one(r"low\.0\[N - 1\] &= (0x[0-9a-f]+);", arith)
    right, left = one(r"\(product\[i \+ N - 1\] >> (\d+)\) \| \(product\[i \+ N\] << (\d+)\)", arith)
    out += [f"def fieldMask : Nat := {mask}", f"def foldRight : Nat := {right}",
            f"def foldLeft : Nat := {left}"]
    for family in ("p384", "p521"):
        curve, params = src[family + ".rs"], src["constants/" + family + ".rs"]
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
        out.append("end " + family.upper())
    return "\n".join([*out, "end Ecdsa.Rust", ""])


def main():
    sources = {name: (ROOT / "crates/ecdsa/src" / name).read_text(encoding="utf-8") for name in PINS}
    if {name: sha(s) for name, s in sources.items()} != PINS:
        raise ValueError("review ECDSA source changes before translating")
    subprocess.run(["lake", "build", "LeanCrypto.Audit"], cwd=FORMAL, check=True)
    logs = FORMAL / ".cache/library-evidence" / f"ecdsa-{time.time_ns()}"
    folder = logs / "Ecdsa"
    folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    lean = ["lean", "-DwarningAsError=true"]
    audit = FORMAL / "Ecdsa/Audit.lean"
    rust = folder / "Rust.lean"
    shared = [FORMAL / "Ecdsa/Montgomery.lean", FORMAL / "Ecdsa/Common.lean", FORMAL / "Ecdsa/Point.lean"]
    shared.append(FORMAL / "Ecdsa/Window.lean")
    curves = [FORMAL / "Ecdsa/P384.lean", FORMAL / "Ecdsa/P521.lean"]
    modules = shared + curves
    jacobian = FORMAL / "Ecdsa/Jacobian.lean"
    modules.append(jacobian)
    for path in [audit, *modules]:
        check_proof(path, path.read_bytes())

    def compile_module(path, root):
        subprocess.run([*lean, "-R", root, "-o", folder / path.with_suffix(".olean").name, path],
                       cwd=FORMAL, env=env, check=True)

    for path in shared:
        compile_module(path, FORMAL)
    controls = [
        ("doubling", "point.rs", "f.add(four_beta, four_beta)",
         "f.add(four_beta, twice_beta)", "Jacobian"),
        ("constant", "constants/p384.rs", "AA87CA22", "AA87CA23", "P384"),
        ("order", "point.rs", "[&a, &b].into_iter()", "[&b, &a].into_iter()", "P521"),
        ("mask", "arithmetic.rs", "low.0[N - 1] &= 0x1ff", "low.0[N - 1] &= 0xff", "P521"),
        ("fold", "arithmetic.rs", "product[i + N] << 55", "product[i + N] << 54", "P521"),
        ("carry", "arithmetic.rs", "take(2 * N + 1)", "take(2 * N + 0)", "P384"),
        ("magnitude", "api.rs", "s.len()..].copy_from_slice(s)", "s.len()..].copy_from_slice(r)", None),
        ("wrapper", "api.rs", "key.try_sign_with_rng(rng, message)",
         "key.try_sign_with_rng(rng, &<$hash>::digest(message))", None),
    ]
    for name, file, site, edit, module in controls:
        changed = {**sources, file: mutate(sources[file], site, edit)}
        if module is None:
            try:
                translate(changed)
            except ValueError as err:
                (logs / (name + ".log")).write_text(str(err), encoding="utf-8")
                continue
            raise ValueError("wrapper mutation was accepted")
        rust.write_text(translate(changed), encoding="utf-8")
        compile_module(rust, logs)
        if module != "Jacobian":
            compile_module(jacobian, FORMAL)
        diagnostic = "`grind` failed" if module == "Jacobian" else "is false"
        reject(FORMAL / "Ecdsa" / (module + ".lean"), diagnostic, logs / (name + ".log"), FORMAL, env)
    rust.write_text(translate(sources), encoding="utf-8")
    compile_module(rust, logs)
    compile_module(jacobian, FORMAL)
    for path in curves:
        compile_module(path, FORMAL)
    result = subprocess.check_output([*lean, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    audit_controls(audit.read_text(encoding="utf-8"), "Ecdsa", logs, FORMAL, env)
    report = {
        "scope": "ECDSA source contracts with trusted Rust lowering, codecs and field operations",
        "rust": PINS, "audit": result.strip(),
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "checked": {p.name: sha(p.read_text(encoding="utf-8"))
                    for p in [Path(__file__), rust, *modules, audit]},
        "rejected": [name for name, *_ in controls] + ["missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(logs)


if __name__ == "__main__":
    main()

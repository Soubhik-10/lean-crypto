"""Check the ECDSA facade methods in pinned rustc MIR for all feature choices."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

import check_ecdsa
from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject

# Exact basic blocks, with @ standing for the receiver's curve module.
# The standalone build prints the shorter unambiguous type and function names.
BLOCKS = {
    "fmt": """
bb0: { _5 = const "RandomizedSigner";
_4 = Formatter::<'_>::debug_struct(copy _2, move _5) -> [return: bb1, unwind continue];
}
bb1: { _3 = &mut _4;
_0 = DebugStruct::<'_, '_>::finish_non_exhaustive(move _3) -> [return: bb2, unwind continue];
}
bb2: { return;
}
""",
    "new": """
bb0: { _3 = RefCell::<&mut R>::new(copy _2) -> [return: bb1, unwind continue];
}
bb1: { _0 = RandomizedSigner::<'_, K, R> { key: copy _1, rng: move _3 };
return;
}
""",
    "verifying_key": """
bb0: { _3 = no_retag copy ((*_1).0: &@SigningKey);
_2 = @SigningKey::verifying_key(copy _3) -> [return: bb1, unwind continue];
}
bb1: { _0 = @VerifyingKey::to_sec1_point(copy _2, const COMPRESSED) -> [return: bb2, unwind continue];
}
bb2: { return;
}
""",
    "sign": """
bb0: { _7 = &((*_1).1: core::cell::RefCell<&mut R>);
_6 = RefCell::<&mut R>::try_borrow_mut(move _7) -> [return: bb1, unwind continue];
}
bb1: { _5 = Result::<RefMut<'_, &mut R>, BorrowMutError>::map_err::<lean_ecdsa::Error, {closure@ecdsa.rs}>(move _6, const ZeroSized: {closure@ecdsa.rs}) -> [return: bb2, unwind continue];
}
bb2: { _4 = <Result<RefMut<'_, &mut R>, lean_ecdsa::Error> as Try>::branch(move _5) -> [return: bb3, unwind continue];
}
bb3: { _8 = discriminant(_4);
switchInt(move _8) -> [0: bb5, 1: bb6, otherwise: bb4];
}
bb4: { unreachable;
}
bb5: { _9 = move ((_4 as Continue).0: core::cell::RefMut<'_, &mut R>);
_3 = move _9;
_12 = no_retag copy ((*_1).0: &@SigningKey);
_11 = &mut _3;
_10 = <RefMut<'_, &mut R> as DerefMut>::deref_mut(move _11) -> [return: bb7, unwind: bb10];
}
bb6: { _0 = <Result<@Signature, lean_ecdsa::Error> as FromResidual<Result<Infallible, lean_ecdsa::Error>>>::from_residual(const Result::<Infallible, lean_ecdsa::Error>::Err(lean_ecdsa::Error {{ }})) -> [return: bb9, unwind continue];
}
bb7: { _13 = no_retag copy (*_10);
_0 = @sign::<R>(copy _12, copy _2, copy _13) -> [return: bb8, unwind: bb10];
}
bb8: { drop(_3) -> [return: bb9, unwind continue];
}
bb9: { return;
}
bb10 (cleanup): { drop(_3) -> [return: bb11, unwind terminate(cleanup)];
}
bb11 (cleanup): { resume;
}
""",
    "sign::{closure#0}": """
bb0: { _0 = lean_ecdsa::Error::new() -> [return: bb1, unwind continue];
}
bb1: { return;
}
""",
    "verify": """
bb0: { _4 = @EncodedPoint::as_bytes(copy _1) -> [return: bb1, unwind continue];
}
bb1: { _0 = @verify(copy _4, copy _2, copy _3) -> [return: bb2, unwind continue];
}
bb2: { return;
}
""",
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def methods(text, curves, claims=None):
    rows = {curve: {} for curve in curves}
    closures = 0
    common = set()
    for method, header, body in re.findall(
            r"^fn ecdsa::<impl at [^>]+>::([^(\n]+)\(([^\n]*)\n(.*?)^}", text, re.M | re.S):
        code = " ".join(body[body.index("bb0:"):].split())
        code = re.sub(r"crates/crypto/src/ecdsa.rs:\d+:\d+: \d+:\d+", "ecdsa.rs", code.replace("\\", "/"))
        if method == "new" and "ConstEvalCounter" in code:
            continue  # CTFE duplicate, not the runtime constructor.
        if method in ("new", "fmt"):
            if method in common:
                raise ValueError("duplicate constructor or formatter")
            common.add(method)
        elif method == "sign::{closure#0}":
            closures += 1
        else:
            if len(curves) == 2:
                curve, = re.findall(r"lean_ecdsa::(p384|p521)::(?:SigningKey|EncodedPoint)", header.split(" -> ")[0])
                code = code.replace("lean_ecdsa::" + curve + "::", "@")
            else:
                curve, = curves
                code = code.replace("lean_ecdsa::" + curve + "::", "@")
                code = re.sub(r"(?<!@)\b(SigningKey::|VerifyingKey::|EncodedPoint::|sign::<R>|verify\(|Signature,)",
                              r"@\1", code)
            row = rows[curve]
            if method == "scheme":
                field = "signer" if "SigningKey" in header else "verifier"
                value, = re.findall(r"Scheme::EcdsaP(384|521);", code)
                if field in row or code != "bb0: { _0 = Scheme::EcdsaP" + value + "; return; }":
                    raise ValueError("unexpected scheme")
                row[field] = value
                if claims is not None:
                    name = method if field == "signer" else method + "#2"
                    claims.add(("crypto/src/ecdsa.rs", name, "Facade.schemes"))
                continue
            if method not in ("verifying_key", "sign", "verify") or method in row:
                raise ValueError("unexpected facade method")
            if method == "verifying_key":
                flag, = re.findall(r"to_sec1_point\(copy _2, const (false|true)\)", code)
                row["compressed"] = flag
                code = code.replace("const " + flag, "const COMPRESSED")
            row[method] = True
            if claims is not None:
                lemma = {"sign": "forwarded", "verify": "verdict", "verifying_key": "uncompressed"}[method]
                claims.add(("crypto/src/ecdsa.rs", method, "Facade." + lemma))
                if method in ("sign", "verify"):
                    claims.add(("crypto/src/ecdsa.rs", method, f"Facade.Signing.{curve}_encoded"))
        if code != " ".join(BLOCKS[method].split()):
            raise ValueError("unexpected " + method + " MIR")
    required = {"signer", "verifier", "compressed", "verifying_key", "sign", "verify"}
    if common != {"new", "fmt"} or closures != len(curves) or any(set(r) != required for r in rows.values()):
        raise ValueError("incomplete ECDSA facade")
    return rows


def bindings(rows):
    result = """import LeanCrypto.Bytes

namespace Facade.Rust
open LeanCrypto

def sign {K R E : Type} {n : Nat} (call : K → Bytes → R → Except E (Field n) × R)
    (borrowError : E) (available : Bool) (k : K) (msg : Bytes) (rng : R) :=
  if available then call k msg rng else (.error borrowError, rng)

def verify (call : Bytes → Bytes → Bytes → Bool) (pk msg raw : Bytes) :=
  call pk msg raw

"""
    for curve, row in rows.items():
        result += (f"def {curve} : Nat × Nat × Bool := "
                   f"({row['signer']}, {row['verifier']}, {row['compressed']})\n")
    return result + "\nend Facade.Rust\n"


def curve_features(selected):
    """Use Cargo's resolved normal dependencies, without dev-feature unification."""
    tree = subprocess.check_output([
        "cargo", "+1.97.1", "tree", "--locked", "-p", "lean-crypto", "--no-default-features",
        "--features", ",".join(selected), "--edges", "normal", "--prefix", "none", "--format", "{lib}|{f}",
    ], cwd=ROOT, text=True)
    actual = re.findall(r"^lean_ecdsa\|([^\n]*)$", tree, re.M)
    expected = [",".join(sorted(selected))] if set(selected) & {"p384", "p521"} else []
    if actual != expected:
        raise ValueError(f"unexpected ECDSA features for {selected}: {actual}")
    return actual


def main():
    folder = FORMAL / "Facade"
    logs = FORMAL / ".cache/library-evidence" / f"facade-{time.time_ns()}"
    out = logs / "Facade"
    out.mkdir(parents=True)
    proof, audit = (folder / name for name in ("Contracts.lean", "Audit.lean"))
    signed = folder / "Signing.lean"
    dependencies = [FORMAL / "Ecdsa" / f"{name}.lean" for name in
                    check_ecdsa.SHARED + check_ecdsa.PUBLIC]
    sources = check_ecdsa.checked_sources()
    for path in (proof, signed, audit, *dependencies):
        check_proof(path, path.read_bytes())
    subprocess.run(["lake", "build", "LeanCrypto.BigEndian", "Adapters.Sha2Compression", "LeanCrypto.Audit"], cwd=FORMAL, check=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    cmd = ["lean", "-DwarningAsError=true"]

    def compile_module(path, root):
        dest = logs / path.relative_to(root).with_suffix(".olean")
        subprocess.run([*cmd, "-R", root, "-o", dest, path], cwd=FORMAL, env=env, check=True)

    def build(curves):
        mir = logs / ("-".join(curves) + ".mir")
        subprocess.run(["cargo", "+1.97.1", "rustc", "--locked", "--lib", "-p", "lean-crypto",
                        "--no-default-features", "--features", ",".join(curves), "--", f"--emit=mir={mir}"],
                       cwd=ROOT, check=True)
        return mir.read_text(encoding="utf-8")

    curves = ["p384", "p521"]
    combined = build(curves)
    claims = set()
    rows = methods(combined, curves, claims)
    graph = {"native-sha2": curve_features(["native-sha2"])}
    for profiles in (["p384"], ["p521"], curves):
        for backend in ([], ["native-sha2"]):
            features = profiles + backend
            graph[",".join(features)] = curve_features(features)
            if features != curves and methods(build(features), profiles) != {c: rows[c] for c in profiles}:
                raise ValueError(f"facade dispatch changed for {features}")
    for method, old, new in [
        ("verify", "p384::verify(copy _4, copy _2, copy _3)", "p384::verify(copy _4, copy _3, copy _2)"),
        ("sign", "p521::sign::<R>(copy _12, copy _2, copy _13)", "p521::sign::<R>(copy _12, copy _2, copy _1)"),
    ]:
        changed = mutate(combined, old, new)
        try:
            methods(changed, curves)
        except ValueError as err:
            if str(err) != "unexpected " + method + " MIR":
                raise
        else:
            raise ValueError("accepted bad argument order")

    rust = out / "Rust.lean"
    wrong = combined.replace("Scheme::EcdsaP521;", "Scheme::EcdsaP384;")
    rust.write_text(bindings(methods(wrong, curves)), encoding="utf-8")
    compile_module(rust, logs)
    reject(proof, "is false", logs / "scheme.log", FORMAL, env)
    rust.write_text(bindings(rows), encoding="utf-8")
    compile_module(rust, logs)
    compile_module(proof, FORMAL)
    # Rebuild the signing dependency chain from the same reviewed sources.
    # A standalone facade run must never consume stale ECDSA oleans.
    backend = logs / "Ecdsa/Rust.lean"
    backend.parent.mkdir()
    backend.write_text(check_ecdsa.translate(sources), encoding="utf-8")
    compile_module(backend, logs)
    witness = logs / "Ecdsa/Witness.lean"
    witness.write_text(check_ecdsa.witnesses(sources), encoding="utf-8")
    compile_module(witness, logs)
    for path in [*dependencies, signed]:
        compile_module(path, FORMAL)
    result = subprocess.check_output([*cmd, "--run", audit], cwd=FORMAL, env=env, text=True).strip()
    audit_controls(audit.read_text(encoding="utf-8"), "Facade", logs, FORMAL, env)
    record_bindings("Facade", claims)
    inputs = [proof, signed, audit, *dependencies, Path(check_ecdsa.__file__).resolve(),
              ROOT / "scripts/ecdsa_limbs.py", ROOT / "scripts/ecdsa_points.py", ROOT / "scripts/check_lean_library.py",
              *(ROOT / "crates/ecdsa/src" / name for name in sources),
              FORMAL / "LeanCrypto/BigEndian.lean", FORMAL / "Adapters/Sha2.lean",
              FORMAL / "Adapters/Sha2Compression.lean",
              Path(__file__).resolve(), ROOT / "crates/crypto/src/ecdsa.rs",
              ROOT / "crates/crypto/src/lib.rs", ROOT / "crates/crypto/Cargo.toml", ROOT / "Cargo.lock",
              FORMAL / "LeanCrypto/Bytes.lean", FORMAL / "LeanCrypto/Audit.lean"]
    report = {
        "audit": result, "features": rows, "ecdsa_features": graph,
        "source": {p.relative_to(ROOT).as_posix(): sha(p.read_text(encoding="utf-8")) for p in inputs},
        "generated": {p.relative_to(logs).as_posix(): sha(p.read_text(encoding="utf-8"))
                      for p in [rust, backend, witness, *logs.glob("*.mir")]},
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "rustc": subprocess.check_output(["rustc", "+1.97.1", "-vV"], cwd=ROOT, text=True).strip(),
        "rejected": ["sign RNG", "verify arguments", "scheme", "missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(report, indent=2) + "\n", encoding="utf-8")
    print(result, logs)


if __name__ == "__main__":
    main()

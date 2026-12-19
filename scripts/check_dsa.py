"""Rebuild DSA trait bindings, variant proofs and their transitive axiom audit."""

import hashlib
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

from dsa_mir import PARAMETERS, bindings

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"

# The family wrappers are modeled by hand. Require review if these inputs change.
WRAPPERS = {
    "ml-dsa": "972de72da3967502af77ae1d7c755df97b361b1d0d162899b05f67a3f1a6c1c2",
    "slh-dsa": "e6fc58d7c589417e4a3c6aa2d182e3897818c1bf8d5c2e8010124dbb32d94be6",
}


def check_inputs():
    for family, digest in WRAPPERS.items():
        path = ROOT / "crates" / family / "src/lib.rs"
        if hashlib.sha256(path.read_text(encoding="utf-8").encode()).hexdigest() != digest:
            raise SystemExit(f"Review {path} against its Lean model before updating the pin")
    lock = tomllib.loads((ROOT / "Cargo.lock").read_text(encoding="utf-8"))
    deps = {"ml-dsa": "0.1.3", "slh-dsa": "0.2.0", "hybrid-array": "0.4.15"}
    found = [(p["name"], p["version"]) for p in lock["package"] if p["name"] in deps]
    if sorted(found) != sorted(deps.items()):
        raise SystemExit(f"Review DSA backend contracts for {found}")
    version = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[1]
    lean = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True)
    if f"version {version}," not in lean:
        raise SystemExit(f"Expected Lean {version}, got {lean}")


def check(build, variants):
    mir = build / "traits.mir"
    subprocess.run(["cargo", "+1.97.1", "rustc", "--locked", "--lib", "-p", "lean-crypto",
                    "--no-default-features", "--features", "ml-dsa,slh-dsa", "--",
                    f"--emit=mir={mir}"], cwd=ROOT, check=True)
    (build / "Dsa").mkdir()
    (build / "Dsa/Rust.lean").write_text(bindings(mir.read_text(encoding="utf-8")), encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=str(build))

    def lean(*args):
        subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=FORMAL, env=env, check=True)

    def compile_module(module, src=FORMAL):
        out = build / (module + ".olean")
        out.parent.mkdir(exist_ok=True)
        lean("-R", src, "-o", out, src / (module + ".lean"))

    for module in ("LeanCrypto/Bytes", "LeanCrypto/Signature", "LeanCrypto/Audit", "Dsa/Traits"):
        compile_module(module)
    compile_module("Dsa/Rust", build)
    for family in ("Ml", "Slh"):
        if any(v.startswith(family) for v in variants):
            compile_module("Dsa/" + family)
    for variant in variants:
        compile_module("Dsa/" + variant)
    lean("--run", "Dsa/Audit.lean", *variants)


if __name__ == "__main__":
    check_inputs()
    variants = [v for v, required in PARAMETERS.values() if required]
    if not variants:
        raise SystemExit("No DSA variant proofs found")
    with tempfile.TemporaryDirectory(prefix="dsa-proofs-") as tmp:
        check(Path(tmp), variants)

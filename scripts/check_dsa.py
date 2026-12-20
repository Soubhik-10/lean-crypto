"""Rebuild DSA trait bindings, variant proofs and their transitive axiom audit."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

from dsa_mir import PARAMETERS, bindings

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"

def check_inputs():
    for family in ("ml-dsa", "slh-dsa"):
        crate = ROOT / "crates" / family
        manifest = FORMAL / "Dsa" / (family + ".json")
        expected = json.loads(manifest.read_text(encoding="utf-8"))
        paths = [crate / "Cargo.toml", *(crate / "src").rglob("*.rs")]
        actual = {p.relative_to(crate).as_posix():
                  hashlib.sha256(p.read_text(encoding="utf-8").encode()).hexdigest()
                  for p in paths}
        if expected != actual:
            raise SystemExit(f"Review {crate} against its Lean model before updating {manifest}")
    # Pin residual reference backends during migration. Native crates use the
    # workspace lockfile like the other in-tree verification targets.
    lock = tomllib.loads((ROOT / "Cargo.lock").read_text(encoding="utf-8"))
    backends = {"ml-dsa": "0.1.3", "slh-dsa": "0.2.0"}
    for entry in lock["package"]:
        name = entry["name"]
        if name in backends and entry["version"] != backends[name]:
            raise SystemExit(f"Review the DSA model against {name} {entry['version']}")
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

"""Rebuild DSA trait bindings, variant proofs and their transitive axiom audit."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import tempfile
import tomllib

from dsa_mir import PARAMETERS, bindings
from dsa_native_mir import ML, SLH, native_bindings
from dsa_ml_wrapper import checked_wrapper

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def check_inputs():
    native_root = FORMAL / "Dsa/Native"
    required = native_root / "required"
    selected = {path.name for path in required.iterdir()} if required.is_dir() else set()
    known = ML.keys() | SLH.keys()
    if not selected <= known or any(not (required / v).is_file() for v in selected):
        raise SystemExit(f"Invalid native proof inventory in {required}")
    for variant in known:
        module = native_root / (variant + ".lean")
        if (variant in selected) != module.is_file():
            raise SystemExit(f"Native proof inventory disagrees with {module}")
    native = {}
    for family, params in (("ml-dsa", ML), ("slh-dsa", SLH)):
        crate = ROOT / "crates" / family
        manifest = FORMAL / "Dsa" / (family + ".json")
        expected = json.loads(manifest.read_text(encoding="utf-8"))
        native[family] = [variant for variant in params if variant in selected]
        paths = [crate / "Cargo.toml", *(crate / "src").rglob("*.rs")]
        actual = {p.relative_to(crate).as_posix():
                  hashlib.sha256(p.read_text(encoding="utf-8").encode()).hexdigest()
                  for p in paths}
        lanes = ROOT / "crates/keccak-lanes"
        for path in [lanes / "Cargo.toml", *(lanes / "src").rglob("*.rs")]:
            actual["../" + path.relative_to(lanes.parent).as_posix()] = hashlib.sha256(
                path.read_text(encoding="utf-8").encode()).hexdigest()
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
    return native


def check_native(build, native, compile_module, lean):
    if not any(native.values()):
        return
    variants = []
    for family, checked in native.items():
        if not checked:
            continue
        suffix = "Ml" if family == "ml-dsa" else "Slh"
        mir = build / f"{suffix}.mir"
        subprocess.run(["cargo", "+1.97.1", "rustc", "--release", "--locked", "--lib",
                        "-p", "lean-" + family, "--", f"--emit=mir={mir}"], cwd=ROOT, check=True)
        target = build / f"Dsa/Native/Rust{suffix}.lean"
        target.write_text(native_bindings(mir.read_text(encoding="utf-8"), family, checked),
                          encoding="utf-8")
        compile_module(f"Dsa/Native/Rust{suffix}", build)
        if family == "slh-dsa":
            for module in ("LeanCrypto/BigEndian", "LeanCrypto/Merkle",
                           "Dsa/Native/SlhTree", "Dsa/Native/SlhLink", "Dsa/Native/Slh"):
                compile_module(module)
        else:
            for module in ("Dsa/Native/MlArithmetic", "Dsa/Native/MlLink"):
                compile_module(module)
        for variant in checked:
            compile_module("Dsa/Native/" + variant)
        variants.extend(checked)
    lean("--run", "Dsa/Native/Audit.lean", *variants)


def check(build, variants, native):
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
    compile_module("Dsa/Native/Parameters")
    for family in ("Ml", "Slh"):
        if any(v.startswith(family) for v in variants):
            compile_module("Dsa/" + family)
            if family == "Ml":
                wrapper = build / "ml-wrapper.mir"
                subprocess.run(["cargo", "+1.97.1", "rustc", "--locked", "--lib", "-p",
                                "lean-ml-dsa", "--", f"--emit=mir={wrapper}"], cwd=ROOT, check=True)
                src = ROOT / "crates/ml-dsa/src"
                generated = checked_wrapper(wrapper.read_text(encoding="utf-8"), src)
                (build / "Dsa/RustMlWrapper.lean").write_text(generated, encoding="utf-8")
                compile_module("Dsa/Native/MlWire")
                compile_module("Dsa/Native/MlHints")
                compile_module("Dsa/RustMlWrapper", build)
                compile_module("Dsa/MlPacking")
                compile_module("Dsa/MlWrapper")
    for variant in variants:
        compile_module("Dsa/" + variant)
    lean("--run", "Dsa/Audit.lean", *variants)
    check_native(build, native, compile_module, lean)


if __name__ == "__main__":
    native = check_inputs()
    variants = [v for v, required in PARAMETERS.values() if required]
    if not variants:
        raise SystemExit("No DSA variant proofs found")
    with tempfile.TemporaryDirectory(prefix="dsa-proofs-") as tmp:
        check(Path(tmp), variants, native)

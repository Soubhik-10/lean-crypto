"""Rebuild DSA trait bindings, variant proofs and their transitive axiom audit."""

import hashlib
import json
import os
from pathlib import Path
import subprocess
import re
import shutil
import time
import tomllib

from check_lean_library import mutate, record_bindings
from dsa_mir import PARAMETERS, bindings
from dsa_native_mir import ML, SLH, native_bindings
from dsa_ml_wrapper import checked_wrapper

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def mir_controls(mir):
    """Change one real method at a time and require rejection at the intended boundary."""
    method = re.search(r"^fn dsa::[^\n]*::sign\(_1: &lean_ml_dsa::SigningKey<MlDsa44>.*?^}", mir, re.M | re.S)
    if not method:
        raise ValueError("missing ML-DSA-44 signing method")
    sign = method[0]
    cases = {
        "scheme": (mir.replace("Scheme::MlDsa44;", "Scheme::MlDsa65;", 1), "wrong scheme"),
        "arguments": (mutate(sign, "copy _2, move _3", "move _3, copy _2"), "unexpected sign MIR"),
        "context": (mutate(sign, "let _4: &[u8; 0]", "let _4: &[u8; 1]"), "expected empty context"),
        "extra call": (mutate(sign, "bb0: {", "bb0: { _0 = extra() -> [return: bb1, unwind continue];"),
                       "unexpected sign MIR"),
        "control flow": (sign[:-1] + "    bb2: { return; }\n}", "unexpected sign MIR"),
        "missing method": ("", "missing MlDsa44 methods"),
        "duplicate method": (sign + "\n" + sign, "duplicate method"),
    }
    rejected = []
    for name, (changed, error) in cases.items():
        try:
            bindings(changed if name == "scheme" else mutate(mir, sign, changed))
        except ValueError as exc:
            if not str(exc).startswith(error):
                raise
            rejected.append(name)
        else:
            raise RuntimeError(f"accepted changed trait MIR: {name}")
    return rejected


def snapshot():
    files = [ROOT / "Cargo.toml", ROOT / "Cargo.lock", FORMAL / "lean-toolchain",
             ROOT / "scripts/check_dsa.py", ROOT / "scripts/check_lean_library.py",
             *(ROOT / "scripts").glob("dsa_*.py"),
             *(FORMAL / "Dsa").rglob("*"), *(FORMAL / "LeanCrypto").glob("*.lean")]
    for crate in ("crypto", "ml-dsa", "slh-dsa", "keccak-lanes"):
        base = ROOT / "crates" / crate
        files.extend([base / "Cargo.toml", *(base / "src").rglob("*.rs")])
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in sorted(files) if p.is_file() and p.suffix != ".md"}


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
    return native, lean.strip()


def check_native(build, native, compile_module, lean, evidence, claims):
    if not any(native.values()):
        return
    compile_module("LeanCrypto/Hash")
    compile_module("LeanCrypto/Shake")
    variants = []
    for family, checked in native.items():
        if not checked:
            continue
        suffix = "Ml" if family == "ml-dsa" else "Slh"
        mir = build / f"{suffix}.mir"
        subprocess.run(["cargo", "+1.97.1", "rustc", "--release", "--locked", "--lib",
                        "-p", "lean-" + family, "--", f"--emit=mir={mir}"], cwd=ROOT, check=True)
        target = build / f"Dsa/Native/Rust{suffix}.lean"
        source = mir.read_text(encoding="utf-8")
        target.write_text(native_bindings(source, family, checked), encoding="utf-8")
        if family == "ml-dsa":
            from dsa_ml_embedded import embedded

            claims.extend(embedded(ROOT, build, source, evidence))
        compile_module(f"Dsa/Native/Rust{suffix}", build)
        if family == "slh-dsa":
            from dsa_slh_wrapper import bindings as slh_bindings
            from dsa_slh_batch import check_batch

            claims.extend(check_batch(ROOT / "crates/slh-dsa"))
            for module in ("LeanCrypto/BigEndian", "LeanCrypto/Merkle",
                           "Dsa/Native/SlhTree", "Dsa/Native/SlhLink", "Dsa/Native/Slh"):
                compile_module(module)
            api = build / "Dsa/Native/RustSlhApi.lean"
            api.write_text(slh_bindings(ROOT / "crates/slh-dsa/src", source), encoding="utf-8")
            compile_module("Dsa/Native/RustSlhApi", build)
            compile_module("Dsa/Native/SlhSchedule")
            for module in ("Dsa/Native/SlhWire", "Dsa/Native/SlhCache",
                           "Dsa/Native/SlhEngine", "Dsa/SlhWrapper", "Dsa/Native/SlhEffects",
                           "Dsa/Native/SlhVerify", "Dsa/Native/SlhConstruction"):
                compile_module(module)
            compile_module("Dsa/Native/SlhBatch")
            compile_module("Dsa/Native/SlhBatchSigning")
            compile_module("Dsa/Native/SlhLiveWots")
            compile_module("Dsa/Native/SlhLiveVerify")
        else:
            for module in ("Dsa/Native/MlArithmetic", "Dsa/Native/MlLink",
                           "Dsa/Native/MlEmbedded", "Dsa/Native/MlTransform"):
                compile_module(module)
            for module in ("MlVerdict", "MlComposition", "MlConvolution", "MlNative", "MlGenerated",
                           "MlReadback", "MlBound", "MlTrial", "MlSigned", "MlRoundtrip"):
                compile_module("Dsa/Native/" + module)
        for variant in checked:
            compile_module("Dsa/Native/" + variant)
        if family == "slh-dsa":
            # The ML sampler and all three native SLH profiles are now available.
            compile_module("Dsa/Native/TraitComposition")
        variants.extend(checked)
        if family == "ml-dsa":
            from dsa_ml_sampling import sampling

            claims.extend(sampling(ROOT))
            compile_module("Dsa/Native/MlSampling")
            compile_module("Dsa/Native/MlMatrix")
            compile_module("Dsa/Native/MlStreams")
    lean("--run", "Dsa/Native/Audit.lean", *variants)

    # Both SHAKE-256 profiles have 64-byte public keys. Reusing the wrong
    # scheme must fail in Lean, independently of the Rust source pins.
    proof = (FORMAL / "Dsa/Native/TraitComposition.lean").read_text(encoding="utf-8")
    wrong = build / "WrongProfile.lean"
    wrong.write_text(mutate(proof, "shake .SlhDsaShake256s", "shake .SlhDsaShake256f"), encoding="utf-8")
    lean(wrong, reject="Scheme.SlhDsaShake256f verifyingKey")
    evidence["rejected"].append("wrong native profile")
    record_bindings("Dsa", claims)


def check(build, variants, native, evidence):
    mir = build / "traits.mir"
    subprocess.run(["cargo", "+1.97.1", "rustc", "--locked", "--lib", "-p", "lean-crypto",
                    "--no-default-features", "--features", "ml-dsa,slh-dsa", "--",
                    f"--emit=mir={mir}"], cwd=ROOT, check=True)
    (build / "Dsa").mkdir()
    source = mir.read_text(encoding="utf-8")
    (build / "Dsa/Rust.lean").write_text(bindings(source), encoding="utf-8")
    evidence["rejected"] = mir_controls(source)
    env = dict(os.environ, LEAN_PATH=str(build))

    def lean(*args, reject=None):
        result = subprocess.run(["lean", "-DwarningAsError=true", *args], cwd=FORMAL, env=env,
                                stdout=subprocess.PIPE, stderr=subprocess.STDOUT, encoding="utf-8")
        with (build / "lean.log").open("a", encoding="utf-8") as log:
            print(*args, file=log)
            log.write(result.stdout)
        if reject:
            if result.returncode == 0 or reject not in result.stdout:
                raise RuntimeError(f"expected {reject}\n{result.stdout}")
        elif result.returncode:
            raise RuntimeError(result.stdout)
        elif args[0] == "--run":
            print(result.stdout.strip())
            evidence["audits"][args[1]] = result.stdout.strip()

    def compile_module(module, src=FORMAL):
        out = build / (module + ".olean")
        out.parent.mkdir(exist_ok=True)
        lean("-R", src, "-o", out, src / (module + ".lean"))

    for module in ("LeanCrypto/Bytes", "LeanCrypto/Signature", "LeanCrypto/Audit", "Dsa/Traits"):
        compile_module(module)
    compile_module("Dsa/Rust", build)
    compile_module("Dsa/Native/Parameters")
    claims = []
    for family in ("Ml", "Slh"):
        if any(v.startswith(family) for v in variants):
            compile_module("Dsa/" + family)
            if family == "Ml":
                wrapper = build / "ml-wrapper.mir"
                subprocess.run(["cargo", "+1.97.1", "rustc", "--locked", "--lib", "-p",
                                "lean-ml-dsa", "--", f"--emit=mir={wrapper}"], cwd=ROOT, check=True)
                src = ROOT / "crates/ml-dsa/src"
                generated = checked_wrapper(wrapper.read_text(encoding="utf-8"), src,
                                            claims if native["ml-dsa"] else None)
                (build / "Dsa/RustMlWrapper.lean").write_text(generated, encoding="utf-8")
                compile_module("Dsa/Native/MlWire")
                compile_module("Dsa/Native/MlHints")
                compile_module("Dsa/RustMlWrapper", build)
                compile_module("Dsa/MlPacking")
                compile_module("Dsa/MlWrapper")
                compile_module("Dsa/MlSigning")
    for variant in variants:
        compile_module("Dsa/" + variant)
    lean("--run", "Dsa/Audit.lean", *variants)
    check_native(build, native, compile_module, lean, evidence, claims)

    # Rebuild one variant in isolation. Run the unmodified audit with the full inventory.
    variant = variants[0]
    module = f"Dsa/{variant}"
    original = (FORMAL / (module + ".lean")).read_text(encoding="utf-8")
    for name, modified, expected in [
        ("missing theorem", mutate(original, "theorem layout", "theorem removed_layout"),
         f"required correctness theorem missing: Dsa.{variant}.layout"),
        ("injected assumption", original + "\npublic axiom Dsa.injected : False\n",
         "unexpected dependency Dsa.injected"),
    ]:
        shadow = build / name.replace(" ", "-")
        # Lean selects the search root by namespace, so include the sibling modules.
        shutil.copytree(build / "Dsa", shadow / "Dsa")
        path = shadow / (module + ".lean")
        path.write_text(modified, encoding="utf-8")
        env["LEAN_PATH"] = os.pathsep.join([str(shadow), str(build)])
        lean("-R", shadow, "-o", path.with_suffix(".olean"), path)
        lean("--run", "Dsa/Audit.lean", *variants, reject=expected)
        evidence["rejected"].append(name)


if __name__ == "__main__":
    build = FORMAL / ".cache/dsa-evidence" / str(time.time_ns())
    build.mkdir(parents=True)
    print(build, flush=True)
    (build / "Cargo.lock").write_bytes((ROOT / "Cargo.lock").read_bytes())
    native, lean_version = check_inputs()
    variants = [v for v, required in PARAMETERS.values() if required]
    if not variants:
        raise SystemExit("No DSA variant proofs found")
    evidence = {
        "version": 1, "traits": variants, "native": native, "lean": lean_version,
        "rustc": subprocess.check_output(["rustc", "+1.97.1", "-vV"], text=True).strip(),
        "cargo": subprocess.check_output(["cargo", "+1.97.1", "-V"], text=True).strip(),
        "inputs": snapshot(), "audits": {}, "passed": False,
    }
    try:
        check(build, variants, native, evidence)
        if snapshot() != evidence["inputs"]:
            raise RuntimeError("DSA inputs changed during verification")
        evidence["passed"] = True
    finally:
        evidence["generated"] = {
            p.relative_to(build).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest()
            for p in [*build.glob("*.mir"), *(build / "Dsa").rglob("Rust*.lean")]}
        (build / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")

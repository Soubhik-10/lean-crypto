#!/usr/bin/env python3
"""Check 160-v1 reference agreement and translated scalar Rust signing and verification."""
import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
from prepare_batching import download

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"
PROFILE = FORMAL / "V160"
spec = importlib.util.spec_from_file_location("translate_sphincs", ROOT / "scripts/translate_sphincs.py")
translation = importlib.util.module_from_spec(spec)
spec.loader.exec_module(translation)
spec = importlib.util.spec_from_file_location("sphincs_parallel", ROOT / "scripts/sphincs_parallel.py")
parallel = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parallel)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def reference_sources(pin):
    sources = {}
    for name, repo in (("scheme", "ethereum/lean-sphincs"), ("model", "leanEthereum/leanVM")):
        entry = pin[name]
        rev = entry["revision"]
        if entry["repository"] != repo or not re.fullmatch("[0-9a-f]{40}", rev):
            raise ValueError(f"invalid {name} revision")
        checkout = FORMAL / ".cache" / ("scheme" if name == "scheme" else "leanVM")
        pinned = (checkout / ".git").exists() and subprocess.check_output(
            ["git", "rev-parse", "--verify", "HEAD"], cwd=checkout, text=True
        ).strip() == rev
        for module, digest in entry["files"].items():
            if not re.fullmatch(r"(?:[a-zA-Z0-9_]+/)+[a-zA-Z0-9_]+\.lean", module):
                raise ValueError(f"invalid reference module {module}")
            if not re.fullmatch("[0-9a-f]{64}", digest):
                raise ValueError(f"invalid reference digest for {module}")
            cache = FORMAL / ".cache/v160-inputs" / rev / module
            local = checkout / "formal" / module
            if cache.exists():
                data = cache.read_bytes()
            elif pinned and local.is_file():
                data = local.read_bytes()
            else:
                url = f"https://raw.githubusercontent.com/{repo}/{rev}/formal/{module}"
                data = download(url)
            if sha(data) != digest:
                raise ValueError(f"reference hash differs for {module}")
            if not cache.exists():
                cache.parent.mkdir(parents=True, exist_ok=True)
                cache.write_bytes(data)
            # The existing proof imports this lemma at its pre-v0.25 path.
            if module == "Proofs/fast/Fast/Keccak.lean":
                module = "Statement/Fast/Keccak.lean"
            sources[module] = data
    return sources


def check(folder, module, env, *, reject=()):
    path = folder / (module + ".lean")
    cmd = ["lean", "-j2", "-DwarningAsError=true", "-R", folder, path]
    if not reject:
        cmd += ["-o", path.with_suffix(".olean")]
    result = subprocess.run(cmd, env=env, cwd=folder, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    path.with_suffix(".log").write_bytes(result.stdout)
    log = result.stdout.decode("utf-8", errors="replace")
    if reject:
        if result.returncode == 0 or any(reason not in log for reason in reject):
            raise RuntimeError(f"{module} did not fail as expected\n{log}")
    elif result.returncode:
        raise RuntimeError(f"{module} failed\n{log}")
    return log


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--translation-run", type=Path, required=True)
    args = parser.parse_args()
    translated = args.translation_run.resolve(strict=True)
    report = translation.load_translation(translated, v160_scalar=True)
    pin = json.loads((PROFILE / "upstream.json").read_text())
    if report["sources"] != pin["rust"]["sources"]:
        raise RuntimeError("Rust sources differ from the 160-v1 pin")
    # Standalone interoperability follows the v160 model, independently of the aggregate VM.
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text())["workspace"]
    crate = tomllib.loads((ROOT / "crates/sphincs/Cargo.toml").read_text())
    reference = workspace["dependencies"]["reference-sphincs"]
    if (crate["dev-dependencies"]["reference-sphincs"].get("workspace") is not True
            or reference["git"] != "https://github.com/" + pin["model"]["repository"]
            or reference["package"] != "lean_sphincs" or reference["rev"] != pin["model"]["revision"]):
        raise RuntimeError("Standalone reference differs from the 160-v1 model pin")
    source_controls = parallel.check_source()
    version = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip()
    if pin["toolchain"] != report["requested_toolchain"]["lean_toolchain"] or not version.startswith(
            "Lean (version " + pin["toolchain"].split(":v")[1] + ","):
        raise RuntimeError("Lean version differs from the 160-v1 pin")
    vectors = ROOT / "crates/sphincs/tests/vectors/v160"
    for name, expected in pin["vectors"].items():
        if sha((vectors / name).read_bytes().replace(b"\r\n", b"\n")) != expected:
            raise RuntimeError(f"v0.25 fixture changed: {name}")

    run = FORMAL / ".cache/v160-runs" / str(time.time_ns())
    run.mkdir(parents=True)
    print(run, flush=True)
    common = reference_sources(pin)
    # Build both the hash models and their proof dependencies in this run.
    # Lake's Batching target only compiles the models.
    ethlib = json.loads((FORMAL / "ethlib.json").read_text())
    for directory, key in (("ethlib-models", "files"), ("ethlib-proofs", "proof_files")):
        for path, digest in ethlib[key].items():
            if not re.fullmatch(r"EthLib/(?:[a-zA-Z0-9_]+/)+[a-zA-Z0-9_]+\.lean", path):
                raise ValueError(f"invalid EthLib module {path}")
            data = (FORMAL / ".cache" / directory / path).read_bytes()
            if sha(data) != digest:
                raise ValueError(f"EthLib hash differs for {path}")
            common[path] = data
    common["Implementation/Shake256.lean"] = (PROFILE / "Shake256.lean").read_bytes()
    for module in ("Batching/Keccak", "RustCrypto/Hash/Statement", "RustCrypto/Models/Simd",
                   "RustCrypto/Models/Compat", "RustCrypto/Models/Parser", "RustCrypto/Common/Chunks",
                   "LeanCrypto/Bytes", "LeanCrypto/BigEndian", "LeanCrypto/Merkle",
                   "LeanCrypto/Signature", "Adapters/V160"):
        path = f"{module}.lean"
        common[path] = (FORMAL / path).read_bytes()
    for module in ("Semantics", "Encoding", "Digest", "Verify", "Roots", "Chains",
                   "Openings", "Layers", "Roundtrip", "Adapter"):
        path = f"V160/{module}.lean"
        common[path] = (FORMAL / path).read_bytes()
    contracts = {
        "LeanSphincs/TypesExternal": FORMAL / "RustCrypto/Models/TypesExternal.lean",
        "LeanSphincs/FunsExternal": FORMAL / "RustCrypto/Models/FunsExternal.lean",
        "RustCrypto/Common/ByteBridge": FORMAL / "RustCrypto/Common/ByteBridge.lean",
        "RustCrypto/Serialization/ReadBytes": FORMAL / "RustCrypto/Serialization/ReadBytes.lean",
        "RustCrypto/Common/ByteRelations": FORMAL / "RustCrypto/Common/ByteRelations.lean",
        "LeanSphincs/Contracts": PROFILE / "Source.lean",
        "LeanSphincs/Index": PROFILE / "Index.lean",
        "LeanSphincs/Hash": PROFILE / "Hash.lean",
        "LeanSphincs/Wots": PROFILE / "Wots.lean",
        "LeanSphincs/Counter": PROFILE / "Counter.lean",
        "LeanSphincs/PublicKey": PROFILE / "PublicKey.lean",
        "LeanSphincs/Path": PROFILE / "Path.lean",
        "LeanSphincs/Layer": PROFILE / "Layer.lean",
        "LeanSphincs/Exhaustion": PROFILE / "Exhaustion.lean",
        "LeanSphincs/Randomizer": PROFILE / "Randomizer.lean",
        "LeanSphincs/Signer": PROFILE / "Signer.lean",
        "LeanSphincs/Cache": PROFILE / "Cache.lean",
        "LeanSphincs/Parent": PROFILE / "Parent.lean",
        "LeanSphincs/Climb": PROFILE / "Climb.lean",
        "LeanSphincs/Walk": PROFILE / "Walk.lean",
        "LeanSphincs/RecoverChains": PROFILE / "RecoverChains.lean",
        "LeanSphincs/RecoverWots": PROFILE / "RecoverWots.lean",
        "LeanSphincs/RecoverLayer": PROFILE / "RecoverLayer.lean",
        "LeanSphincs/ForsClimb": PROFILE / "ForsClimb.lean",
        "LeanSphincs/RecoverFors": PROFILE / "RecoverFors.lean",
        "LeanSphincs/Verifier": PROFILE / "Verifier.lean",
        "LeanSphincs/PublicLeaf": PROFILE / "PublicLeaf.lean",
        "LeanSphincs/BuildTop": PROFILE / "BuildTop.lean",
        "LeanSphincs/Standalone": PROFILE / "Standalone.lean",
        "LeanSphincs/SignWots": PROFILE / "SignWots.lean",
        "LeanSphincs/SignLayer": PROFILE / "SignLayer.lean",
        "LeanSphincs/SignFors": PROFILE / "SignFors.lean",
        "LeanSphincs/SignPrepared": PROFILE / "SignPrepared.lean",
        "LeanSphincs/Fork": PROFILE / "Fork.lean",
    }
    models = {module: path.read_bytes() for module, path in contracts.items()}
    variant, = report["results"]
    name = variant["variant"]
    funs = (translated / name / "Funs.lean").read_bytes()
    if sha(funs) != variant["generated_sha256"]["Funs.lean"]:
        raise RuntimeError("changed translated signer")
    models["LeanSphincs/ForkSigner"] = parallel.replay(funs.decode(), models)
    models["LeanSphincs/Parallel"] = (PROFILE / "Parallel.lean").read_bytes()
    models["Audit"] = (PROFILE / "Audit.lean").read_bytes()
    for path, data in {**common, **models}.items():
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b", data):
            raise RuntimeError(f"proof escape in {path}")
    # The canonical scheme and leanVM have separate import roots. None of the
    # 144-bit Statement modules is imported into this environment.
    deps = os.getenv("LEAN_PATH")
    if not deps:
        raise RuntimeError("set LEAN_PATH to the 4.36 proof dependencies listed in formal/V160/README.md")
    env = os.environ | {"LEAN_PATH": os.pathsep.join([str(run), deps])}
    for path, data in common.items():
        (run / path).parent.mkdir(parents=True, exist_ok=True)
        (run / path).write_bytes(data)
        check(run, path.removesuffix(".lean"), env)
    evidence = {
        "scope": "160-v1 reference agreement and scalar Rust key generation, signing and verification",
        "complete_source_refinement": False,
        "parallel": {
            "scope": "Recognized lower-tree fork and cached signing using scalar kernels",
            "assumptions": ["source recognizer", "value clone and disjoint slice semantics",
                            "Rayon completes both closures once and returns results in argument order"],
            "recognizer_sha256": sha(Path(parallel.__file__).read_bytes()),
            "rejected_source_changes": source_controls,
        },
        "lean": version, "pins": pin, "translation_report_sha256": sha((translated / "report.json").read_bytes()),
        "proof_inputs": {p: sha(data) for p, data in {**common, **models}.items()},
        "driver_sha256": sha(Path(__file__).read_bytes()), "backends": {},
    }
    for module, data in models.items():
        path = run / (module + ".lean")
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        log = check(run, module, env)
        if module in ("LeanSphincs/TypesExternal", "LeanSphincs/FunsExternal"):
            body = module.removesuffix("External")
            file = Path(body).name + ".lean"
            content = (translated / name / file).read_bytes()
            if sha(content) != variant["generated_sha256"][file]:
                raise RuntimeError("changed translated body: " + name)
            (run / (body + ".lean")).write_bytes(content)
            check(run, body, env)
    if "audited " not in log:
        raise RuntimeError("missing 160-v1 audit result")
    evidence["backends"][name] = {"audit": log.strip(), "bodies": variant["generated_sha256"]}
    print(name, log.strip(), flush=True)

    # Compile bad audit inputs separately, with the same already-checked imports.
    audit = models["Audit"]
    controls = {
        "MissingTheorem": (b"`V160.Source.sign_parallel_eq_cached,", b"`V160.missing,",
                           "missing required 160-v1 theorem V160.missing"),
        "UnexpectedAxiom": (b"run_cmd do", b"public axiom V160.unsupported : False\nrun_cmd do",
                            "unexpected assumption V160.unsupported"),
    }
    for module, (site, replacement, error) in controls.items():
        if audit.count(site) != 1:
            raise RuntimeError("changed audit control site")
        (run / (module + ".lean")).write_bytes(audit.replace(site, replacement))
        check(run, module, env, reject=(error,))

    # Recompile a private copy. A parse error or failed import is not a passing control.
    changed = run / "changed"
    (changed / "LeanSphincs").mkdir(parents=True)
    for file in (run / "LeanSphincs").glob("*"):
        if file.name.startswith(("Types.", "TypesExternal.", "FunsExternal.")) or file.name == "Contracts.lean":
            (changed / "LeanSphincs" / file.name).write_bytes(file.read_bytes())
    body = (run / "LeanSphincs/Funs.lean").read_bytes()
    site = b"def v160.params.TARGET_SUM : Std.U16 := 375#u16"
    if body.count(site) != 1:
        raise RuntimeError("changed target sum control site")
    (changed / "LeanSphincs/Funs.lean").write_bytes(body.replace(site, site.replace(b"375", b"374")))
    env["LEAN_PATH"] = os.pathsep.join([str(changed), str(run), deps])
    check(changed, "LeanSphincs/Funs", env)
    check(changed, "LeanSphincs/Contracts", env, reject=("params.TARGET_SUM", "unsolved goals"))
    evidence["negative_controls"] = [*controls, "translated target sum 374 rejected"]
    if translation.load_translation(translated, v160_scalar=True) != report:
        raise RuntimeError("translation changed during proof run")
    (run / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(run / "evidence.json", flush=True)


if __name__ == "__main__":
    main()

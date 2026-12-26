#!/usr/bin/env python3
"""Translate the lean-crypto facade and link it to a completed 160-v1 scalar proof."""
from collections import Counter
import importlib.util
import json
import os
from pathlib import Path
import re
import shutil
import subprocess
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
spec = importlib.util.spec_from_file_location("scalar", ROOT / "scripts/check_sphincs_v160.py")
scalar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scalar)


def snapshot():
    return {name: scalar.sha((ROOT / "crates/crypto" / name).read_bytes()) for name in
            ("Cargo.toml", "src/lib.rs", "src/traits.rs", "src/sphincs.rs")}


def translate(dest, report):
    """Use the same Charon, driver, Aeneas and scalar target as lean-sphincs."""
    manifest = json.loads((ROOT / report["extraction_run"] / "manifest.json").read_bytes())
    charon = Path(shutil.which("charon")).resolve()
    aeneas = Path(shutil.which("aeneas")).resolve()
    tools = manifest["charon_binary"]
    if (scalar.sha(charon.read_bytes()) != tools["binary_sha256"]
            or scalar.sha(charon.with_name("charon-driver").read_bytes()) != tools["driver_sha256"]
            or scalar.sha(aeneas.read_bytes()) != report["aeneas_binary"]["sha256"]):
        raise ValueError("facade and scalar translation tools differ")

    dest.mkdir(exist_ok=True)
    env = os.environ | {"RUSTFLAGS": ""}
    env.pop("CARGO_ENCODED_RUSTFLAGS", None)
    env.setdefault("CARGO_TARGET_DIR", str(ROOT / "formal/.cache/extraction-targets/scalar"))
    llbc = dest / "lean_crypto.llbc"
    command = [charon, "cargo", "--sysroot", "default", "--preset", "aeneas", "--error-on-warnings",
               "--dest-file", llbc, "--", "--lib", "-p", "lean-crypto", "--no-default-features",
               "--locked", "--features", "sphincs,lean-sphincs/v160", *scalar.translation.extraction.VARIANTS["scalar"][1]]
    subprocess.run(command, env=env, cwd=ROOT, check=True)
    data = json.loads(llbc.read_bytes())
    if (data["has_errors"] or data["translated"]["crate_name"] != "lean_crypto"
            or data["translated"]["target_information"] != manifest["variants"][0]["target"]):
        raise ValueError("invalid scalar facade extraction")
    subprocess.run([aeneas, "-backend", "lean", "-split-files", "-gen-lib-entry", "-emit-json",
                    "-warnings-as-errors", "-no-progress-bar", "-sequential", "-max-error-spans", "2",
                    "-dest", dest, llbc], cwd=ROOT, check=True)


def link(dest):
    """Keep generated trait dictionaries and bodies, excluding unrelated derives and external stubs."""
    inventory = json.loads((dest / "translation.json").read_bytes())
    methods = [f["rust_name"] for f in inventory["functions"] if f["is_local"] and not f["is_opaque"]
               and f["source"]["file"] == "crates/crypto/src/sphincs.rs"]
    required = Counter(["scheme", "scheme", "sign", "verifying_key", "from", "as_ref", "verify"])
    if not required <= Counter(name.rsplit("::", 1)[-1] for name in methods):
        raise ValueError("missing translated sphincs facade method")

    def section(file, first, stop):
        text = (dest / file).read_text(encoding="utf-8")
        if text.count(first) != 1 or text.count(stop) != 1 or text.index(first) >= text.index(stop):
            raise ValueError("changed facade declaration layout: " + file)
        return text[text.index(first):text.index(stop)]

    types = section("Types.lean", "/-- [lean_crypto::Scheme]", "end lean_crypto")
    verify, = (name for name in methods if name.endswith("::verify"))
    funcs = section("Funs.lean", f"/-- [{verify}]", "/-- [lean_crypto::sphincs::{impl core::clone")
    # Aeneas qualifies the local method with 'impl' to avoid the field of the same name.
    accessor = "lean_sphincs.v160.signing.SigningKey.public_key self"
    if funcs.count(accessor) != 1:
        raise ValueError("changed public_key binding")
    funcs = funcs.replace(accessor, "lean_sphincs.v160.signing.SigningKey.impl.public_key self")
    return """module
public import LeanSphincs.Funs
@[expose] public section
open Aeneas Aeneas.Std Result lean_sphincs
set_option linter.unusedVariables false
noncomputable section
namespace lean_crypto
""" + types + funcs + "\nend lean_crypto\n"


def verify(run, bindings):
    env = os.environ | {"LEAN_PATH": str(run) + os.pathsep + os.environ["LEAN_PATH"]}
    modules = {
        "FacadeBindings": bindings.encode(),
        "Facade": (HERE / "Facade.lean").read_bytes(),
        "LeanCrypto/Audit": (HERE.parent / "LeanCrypto/Audit.lean").read_bytes(),
        "FacadeAudit": (HERE / "FacadeAudit.lean").read_bytes(),
    }
    for name, data in modules.items():
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b", data):
            raise ValueError("proof escape in " + name)
        (run / (name + ".lean")).write_bytes(data)
        log = scalar.check(run, name, env)
    if "audited 160-v1 facade" not in log:
        raise RuntimeError("missing facade audit")

    # Compile each modified binding successfully before requiring the specific proof to fail.
    controls = {
        "WrongTag": ("ok Scheme.LeanSphincs160", "ok Scheme.LeanSphincs", ("signer.scheme sk", "verifier.scheme pk")),
        "DropLast": ("SigningKey.sign self message",
                     "SigningKey.sign self (Aeneas.Std.Array.make 40#usize (message.val.set 39 0#u8))",
                     ("signer.sign sk msg",)),
    }
    for name, (site, replacement, expected) in controls.items():
        if bindings.count(site) != len(expected):
            raise ValueError("changed facade control site: " + name)
        changed = run / name
        changed.mkdir(exist_ok=True)
        (changed / "FacadeBindings.lean").write_text(bindings.replace(site, replacement), encoding="utf-8")
        (changed / "Facade.lean").write_bytes(modules["Facade"])
        local = env | {"LEAN_PATH": str(changed) + os.pathsep + env["LEAN_PATH"]}
        scalar.check(changed, "FacadeBindings", local)
        scalar.check(changed, "Facade", local, reject=("not definitionally equal", *expected))
    return {"audit": log.strip(), "negative_controls": list(controls),
            "modules": {k: scalar.sha(v) for k, v in modules.items()}}


def main(path, translation):
    run = path.parent
    if path.name != "evidence.json" or run.parent != HERE.parent / ".cache/v160-runs":
        raise ValueError("expected a completed 160-v1 proof run")
    proof = json.loads(path.read_bytes())
    report = scalar.translation.load_translation(translation, v160_scalar=True)
    imports = {"LeanSphincs/SignPrepared": "V160/SignPrepared.lean", "V160/Adapter.lean": "V160/Adapter.lean",
               "Adapters/V160.lean": "Adapters/V160.lean"}
    if (proof["translation_report_sha256"] != scalar.sha((translation / "report.json").read_bytes())
            or proof["pins"] != json.loads((HERE / "upstream.json").read_bytes())
            or proof["pins"]["rust"]["sources"] != report["sources"]
            or proof["driver_sha256"] != scalar.sha(Path(scalar.__file__).read_bytes())
            or any(proof["proof_inputs"][name] != scalar.sha((HERE.parent / file).read_bytes())
                   for name, file in imports.items())
            or proof["backends"]["scalar"]["bodies"] != report["results"][0]["generated_sha256"]):
        raise ValueError("stale scalar proof or translation")
    sources = snapshot()
    dest = run / "facade"
    translate(dest, report)
    results = verify(run, link(dest))
    if sources != snapshot() or scalar.translation.extraction.source_snapshot() != report["sources"]:
        raise ValueError("source changed during facade proof")
    evidence = results | {
        "scope": "lean-crypto sphincs facade on the scalar 160-v1 target",
        "scalar_evidence": scalar.sha(path.read_bytes()), "sources": sources,
        "checker": scalar.sha(Path(__file__).read_bytes()),
        "translation": scalar.translation.binding_hashes(dest),
        "llbc": scalar.sha((dest / "lean_crypto.llbc").read_bytes()),
    }
    (run / "Facade.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(results["audit"])


if __name__ == "__main__":
    main(*(Path(arg).resolve(strict=True) for arg in sys.argv[1:]))

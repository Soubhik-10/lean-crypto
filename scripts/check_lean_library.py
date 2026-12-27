#!/usr/bin/env python3
"""Check the standalone Lean library and adapter models, without a Rust backend claim."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

ROOT = Path(__file__).resolve().parents[1]
FORMAL = ROOT / "formal"


def record_bindings(group, bindings):
    """Stage recognized Rust bodies for the job's final join with the Lean audit."""
    audit = os.environ.get("LEAN_COVERAGE_AUDIT")
    if not audit:
        return
    with Path(audit).with_name("bindings.jsonl").open("a", encoding="utf-8") as output:
        for path, name, witness in sorted(set(bindings)):
            print(json.dumps([group, path, name, witness]), file=output)


def check_proof(path, data):
    if re.search(rb"\b(?:sorry|sorryAx|admit|axiom|native_decide|run_cmd)\b|skipKernelTC|ofReduceBool|implemented_by", data):
        raise RuntimeError("unproved model or proof escape: " + str(path))


def reject(path, expected, log, cwd, env=None, *, run=False):
    command = ["lean", "-DwarningAsError=true"]
    if env is None:
        command = ["lake", "env", *command]
    if run:
        command.append("--run")
        env = (os.environ if env is None else env).copy()
        env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(path.parent), env.get("LEAN_PATH")]))
    command.append(str(path))
    with log.open("w", encoding="utf-8") as stream:
        result = subprocess.run(command, cwd=cwd, env=env, stdout=stream, stderr=subprocess.STDOUT)
    if result.returncode == 0 or expected not in log.read_text(encoding="utf-8"):
        raise RuntimeError("negative control did not fail as expected: " + str(log))


def mutate(text, site, replacement):
    if text.count(site) != 1:
        raise RuntimeError("expected one occurrence of: " + site)
    return text.replace(site, replacement)


def audit_controls(audit, namespace, logs, cwd, env=None):
    """Exercise the actual audit for this scheme, with its own imports and namespace."""
    bad = namespace + ".Control.bad"
    missing = namespace + ".Control.missing_contract"
    injection = (f"public axiom {bad} : False\n"
                 f"public theorem {namespace}.Control.rejected : False := {bad}\n")
    # Load the injected assumption alongside the same compiled modules as the real audit.
    injected = logs / "Injected.lean"
    injected.write_text("module\n" + injection, encoding="utf-8")
    lean = ["lake", "env", "lean"] if env is None else ["lean"]
    subprocess.run([*lean, "-R", str(logs), "-o", str(injected.with_suffix(".olean")),
                    str(injected)], cwd=cwd, env=env, check=True)
    site = "let modules := #["
    assumption = mutate(audit, site, site + "`Injected,")
    site = "let required : List Name := ["
    cases = [
        ("negativeAssumption", assumption, "unexpected dependency " + bad),
        ("negativeMissingContract", mutate(audit, site, site + "`" + missing + ","),
         "required correctness theorem missing: " + missing),
    ]
    for name, source, diagnostic in cases:
        path = logs / (name + ".lean")
        path.write_text(source, encoding="utf-8")
        reject(path, diagnostic, path.with_suffix(".log"), cwd, env, run=True)


def snapshot():
    files = [FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "lake-manifest.json",
             FORMAL / "LeanCrypto.lean",
             Path(__file__).resolve(), *sorted((FORMAL / "LeanCrypto").rglob("*.lean")),
             *sorted((FORMAL / "Adapters").rglob("*.lean"))]
    # These are the Rust sources the 160-v1 model was compared with, not extracted code.
    src = ROOT / "crates/sphincs/src"
    files += [src / "lib.rs", src / "params.rs", src / "v160/mod.rs", src / "v160/params.rs", src / "hash.rs"]
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes().replace(b"\r\n", b"\n")).hexdigest()
            for p in files}


def main():
    before = snapshot()
    version = subprocess.check_output(["lake", "env", "lean", "--version"], cwd=FORMAL, text=True).strip()
    pin = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[1]
    if not version.startswith(f"Lean (version {pin},"):
        raise RuntimeError("Lean version differs from lean-toolchain")
    logs = FORMAL / ".cache/library-evidence" / str(time.time_ns())
    logs.mkdir(parents=True)
    for name in before:
        if name.endswith(".lean"):
            check_proof(name, (ROOT / name).read_bytes())
    subprocess.run(["lake", "build", "LeanCrypto", "Adapters"], cwd=FORMAL, check=True)
    adapters = FORMAL / "Adapters"
    audit = adapters / "Audit.lean"
    subprocess.run(["lake", "env", "lean", "-DwarningAsError=true", "--run", str(audit)],
                   cwd=FORMAL, check=True)
    audit_controls(audit.read_text(encoding="utf-8"), "Adapters", logs, FORMAL)
    compression = (adapters / "Sha2Compression.lean").read_text(encoding="utf-8")
    path = logs / "negativeRoundConstant.lean"
    path.write_text(mutate(compression, "0x428a2f98d728ae22", "0x428a2f98d728ae23"), encoding="utf-8")
    reject(path, "is false", path.with_suffix(".log"), FORMAL)
    for index, (module, site, replacement) in enumerate([
        ("MlDsa44", "k (frame m.context m.text) raw", "k (frame [] m.text) raw"),
        ("V160", "xs.length == 6772", "xs.length == 6771"),
        ("Sha2", "0xcbbb9d5dc1059ed8", "0xcbbb9d5dc1059ed9"),
        ("Sha2", "0x80 :: List.replicate (zeros n) 0 ++", "0x81 :: List.replicate (zeros n) 0 ++"),
        ("Sha2", "++ BigEndian.encode 16 (8 * n)", "++ BigEndian.encode 16 n"),
        ("Sha2", "| .sha384 => 6 | .sha512 => 8", "| .sha384 => 7 | .sha512 => 8"),
    ]):
        original = (adapters / (module + ".lean")).read_text(encoding="utf-8")
        path = logs / f"negative{module}_{index}.lean"
        path.write_text(mutate(original, site, replacement), encoding="utf-8")
        reject(path, "unsolved goals", path.with_suffix(".log"), FORMAL)
    shake = (FORMAL / "LeanCrypto/Shake.lean").read_text(encoding="utf-8")
    reader = (FORMAL / "LeanCrypto/Hash.lean").read_text(encoding="utf-8")
    controls = [
        ("rate128", shake, ".shake128 => 168", ".shake128 => 136"),
        ("rate256", shake, ".shake256 => 136", ".shake256 => 168"),
        ("suffix", shake, "else 0x1f ::", "else 0x01 ::"),
        ("sharedByte", shake, "then [0x9f]", "then [0x1f]"),
        ("laneOrder", shake, "=> block packed states n lane", "=> block packed states n lane.rev"),
        ("squeeze", shake, "block permute s (i / rate m)", "block permute s (i / rate m + 1)"),
        ("offset", reader, ".drop r.offset,", ".drop (r.offset + 1),"),
    ]
    for name, source, site, replacement in controls:
        path = logs / f"negativeShake_{name}.lean"
        path.write_text(mutate(source, site, replacement), encoding="utf-8")
        reject(path, "unsolved goals", path.with_suffix(".log"), FORMAL)
    if before != snapshot():
        raise RuntimeError("library inputs changed during checking")
    evidence = {"xof": {"modes": ["SHAKE128", "SHAKE256"], "permutation": "supplied",
                        "rejected": [case[0] for case in controls]},
                "scope": "Lean models only, conditional on supplied backend contracts",
                "schemes": ["leanSPHINCS-160-v1", "ML-DSA-44 (FIPS 204, pure mode)"],
                "sha2": {"modes": ["SHA-384", "SHA-512"], "compression": "Lean reference"},
                "lean": version, "sources": before,
                "rejected": ["missing contract", "injected assumption", "dropped context", "wrong signature length",
                             "SHA-2 initial word", "SHA-2 round constant", "SHA-2 padding marker",
                             "SHA-2 length in bytes", "SHA-384 output width"]}
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs / "evidence.json")


if __name__ == "__main__":
    main()

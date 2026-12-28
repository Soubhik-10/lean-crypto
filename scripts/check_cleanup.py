"""Check signing and hash lifetimes against freshly elaborated Rust drops."""
import hashlib
import json
import os
import re
import subprocess
import time
import tomllib

from check_lean_library import ROOT, FORMAL, audit_controls, check_proof, record_bindings, reject
import cleanup_buffers
import cleanup_dsa
import cleanup_mir

FEATURES = {"ml-dsa": "shared-shake", "slh-dsa": "shared-shake", "shake": "",
            "sphincs": "shared-shake,v160-parallel", "ecdsa": "native-sha2"}
RUST = "+1.97.1"


def snapshot():
    paths = [ROOT / name for name in ("Cargo.toml", "Cargo.lock", "formal/lean-toolchain",
             "formal/LeanCrypto/Audit.lean",
             "formal/Cleanup.lean", "formal/CleanupAudit.lean", "scripts/check_lean_library.py",
             "scripts/dsa_native_mir.py", "scripts/dsa_slh_wrapper.py", "scripts/check_cleanup.py",
             "scripts/cleanup_buffers.py", "scripts/sphincs_parallel.py", "scripts/cleanup_dsa.py", "scripts/cleanup_mir.py")]
    for crate in FEATURES:
        root = ROOT / "crates" / crate
        paths.append(root / "Cargo.toml")
        paths.extend((root / "src").rglob("*.rs"))
    return {p.relative_to(ROOT).as_posix(): hashlib.sha256(p.read_bytes()).hexdigest() for p in paths}


def exit_rows(method):
    """Share proofs for identical unwind obligations within one frame."""
    def option(n):
        return "none" if n is None else f"some {n}"

    return sorted({f"⟨{e['live']}, {e['drops']}, {option(e['pending'])}, {option(e['draw'])}⟩"
                   for e in method["unwind"]})


def generate(graphs):
    def events(ops):
        return "[" + ", ".join("." + " ".join(map(str, op)) for op in ops) + "]"

    lines = ["import Cleanup", "namespace Cleanup", "set_option maxRecDepth 4096"]
    arrays = {slot: [] for slot in cleanup_mir.ARRAYS}
    for crate, methods in graphs.items():
        group = crate.replace("-", "_")
        names = []
        exits = []
        for index, method in enumerate(methods):
            name = f"{group}_{index}"
            names.append(name)
            layout = ", ".join(f"({n}, .{role})" for n, role in method["layout"].items())
            lines.append(f"def {name} : Frame := ⟨[{layout}], [")
            entries = []
            for start, ops, end in method["edges"]:
                entries.append(f"  ⟨{list(start)}, {events(ops)}, {list(end)}⟩")
            lines.append(",\n".join(entries) + "]⟩")
            exits.extend(exit_rows(method))
            if method["returns"]:
                (n, slot), = method["locations"].items()
                rows = ", ".join(f"(.{kind}, {events(ops)})" for kind, ops in method["returns"])
                lifetime = f"({n}, [{rows}])"
                if slot == "sk_prf":
                    caller = method["function"].split("(", 1)[0].rsplit("::", 1)[-1]
                    lifetime = f'("{caller}", {lifetime})'
                arrays[slot].append(lifetime)
        lines.append(f"theorem {group} (es : Frame) (h : es ∈ [{', '.join(names)}]) : Sound es := by")
        lines.append(f"  have ok : [{', '.join(names)}].all checked = true := by decide")
        lines.append("  intro s xs t path\n  exact of_checked (List.all_eq_true.mp ok es h) path")
        lines.append(f"def {group}Exits : List Unwind := [\n  " + ",\n  ".join(exits) + "]")
        lines.append(f"theorem {group}_unwind (e : Unwind) (h : e ∈ {group}Exits) : Resumes e := by")
        lines.append(f"  have ok : {group}Exits.all checkUnwind = true := by decide")
        lines.append("  exact unwind_checked (List.all_eq_true.mp ok e h)")
    input_frame, = arrays["input"]
    signature, = arrays["serialized"]
    lines.append("def prfCallers : List (String × Lifetime) := [" + ", ".join(arrays["sk_prf"]) + "]")
    lines.append(f"def randomizerInput : Lifetime := {input_frame}")
    lines.append(f"def signingOutput : Lifetime := {signature}")
    lines.append("""
theorem sphincs_prf :
    prfCallers.map Prod.fst = ["key_gen", "from_seed", "sign_with_limit", "sign", "sign_parallel"] ∧
    ∀ frame ∈ prfCallers.map Prod.snd, frame.2 = [(.normal, cleared frame.1)] := by decide

theorem sphincs_input :
    randomizerInput.2 = [(.normal, cleared randomizerInput.1)] := by decide

theorem sphincs_serialized : signingOutput.2 = [
    (.counter, cleared signingOutput.1),
    (.randomizer, [.finish]),
    (.success, [.own signingOutput.1, .publish signingOutput.1, .finish])] := by decide

def signingDraws := (ml_dsaExits ++ slh_dsaExits ++ ecdsaExits).filter (·.draw.isSome)

theorem signing_rng : signingDraws.length = 4 ∧
    ∀ e ∈ signingDraws, Resumes e ∧ ∃ n, e.draw = some n ∧ n ∈ e.drops := by
  have ok : signingDraws.all checkUnwind = true := by decide
  refine ⟨by decide, ?_⟩
  intro e h
  have done := unwind_checked (List.all_eq_true.mp ok e h)
  have live := (List.mem_filter.mp h).2
  cases slot : e.draw with
  | none => simp [slot] at live
  | some n => exact ⟨done, n, rfl, done.2.2.1 n slot⟩
""")
    return "\n".join([*lines, "end Cleanup", ""])


def projected_methods(graphs, inputs):
    """Only normal-return slots in audited frames. Skip ambiguous Rust sites."""
    for crate, frames in graphs.items():
        sources = {path: (ROOT / path).read_text(encoding="utf-8") for path in inputs
                   if path.startswith(f"crates/{crate}/src/") and path.endswith(".rs")}
        for frame in frames:
            head = frame["function"].replace("\\", "/")
            method = head.split("(", 1)[0].rsplit("::", 1)[-1]
            site = re.search(r"<impl at (crates/[^:]+\.rs):", head)
            paths = [os.path.normpath(site[1]).replace("\\", "/")] if site else sources
            matches = [path for path in paths if path in sources
                       for _ in re.finditer(r"\bfn\s+" + re.escape(method) + r"\b", sources[path])]
            if len(matches) == 1:
                yield matches[0].removeprefix("crates/"), method, "Cleanup." + crate.replace("-", "_")


def main():
    before = snapshot()
    build = FORMAL / ".cache/library-evidence" / f"cleanup-{time.time_ns()}"
    (build / "LeanCrypto").mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=str(build))
    locked = tomllib.loads((ROOT / "Cargo.lock").read_text())["package"]
    if [p["version"] for p in locked if p["name"] == "zeroize"] != ["1.9.1"]:
        raise ValueError("review the Zeroizing drop contract")
    controls = cleanup_dsa.check(ROOT) + cleanup_buffers.check(ROOT)
    rustc = subprocess.check_output(["rustc", RUST, "-vV"], text=True)
    graphs = {}
    for crate, features in FEATURES.items():
        mir = build / (crate + ".mir")
        args = ["--features", features] if features else []
        subprocess.run(["cargo", RUST, "rustc", "--locked", "--lib", "-p", "lean-" + crate,
                        *args, "--", "--emit=mir=" + str(mir)], cwd=ROOT, check=True)
        graphs[crate] = cleanup_mir.extract(crate, mir.read_text(encoding="utf-8"))
    cleanup_mir.reject_early_return((build / "ecdsa.mir").read_text(encoding="utf-8"))
    controls.append("early-point-return")
    cleanup_mir.reject_counter_bypass((build / "sphincs.mir").read_text(encoding="utf-8"))
    controls.append("v160-early-counter-return")
    source = build / "RustCleanup.lean"
    source.write_text(generate(graphs), encoding="utf-8")
    audit = FORMAL / "CleanupAudit.lean"
    lean = ["lean", "-DwarningAsError=true"]
    for root, name in ((FORMAL, "LeanCrypto/Audit"), (FORMAL, "Cleanup"), (build, "RustCleanup")):
        path = root / (name + ".lean")
        check_proof(path, path.read_bytes())
        subprocess.run([*lean, "-R", root, "-o", build / (name + ".olean"), path],
                       cwd=FORMAL, env=env, check=True)
    check_proof(audit, audit.read_bytes())
    result = subprocess.check_output([*lean, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    (build / "audit.log").write_text(result, encoding="utf-8")
    audit_controls(audit.read_text(encoding="utf-8"), "Cleanup", build, FORMAL, env)

    # Keep all surrounding annotations and the pop, but delete one wipe.
    bad = build / "NoWipe.lean"
    code = source.read_text(encoding="utf-8")
    start = code.index(".wipe ")
    bad.write_text(code[:start] + code[code.index(", ", start) + 2:], encoding="utf-8")
    reject(bad, "is false", build / "NoWipe.log", FORMAL, env)
    changed, count = re.subn(r"\.retire (\d+)", r".retire \1, .access \1", code, count=1)
    if not count:
        raise ValueError("no manual buffer retirement")
    late = build / "LateAccess.lean"
    late.write_text(changed, encoding="utf-8")
    reject(late, "is false", build / "LateAccess.log", FORMAL, env)
    controls.append("access-after-wipe")
    for name, frame in cleanup_mir.unwind_mutants((build / "ml-dsa.mir").read_text(encoding="utf-8")):
        bad = build / (name + ".lean")
        rows = ",\n  ".join(exit_rows(frame))
        bad.write_text("import Cleanup\nopen Cleanup\n"
                       f"example : ([{rows}] : List Unwind).all checkUnwind = true := by decide\n",
                       encoding="utf-8")
        reject(bad, "is false", bad.with_suffix(".log"), FORMAL, env)
        controls.append(name)
    controls.append("wrong-draw-borrow")
    if before != snapshot():
        raise ValueError("cleanup inputs changed during check")
    record_bindings("Cleanup", projected_methods(graphs, before))
    evidence = dict(rustc=rustc, lean=subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True),
                    features=FEATURES, inputs=before, projection=graphs,
                    rejected=controls + ["missing-wipe", "missing-theorem", "unexpected-assumption"])
    (build / "evidence.json").write_text(json.dumps(evidence, indent=2), encoding="utf-8")
    print(build)


if __name__ == "__main__":
    main()

"""Check the opt-in scalar SHAKE stream against Rust 1.97.1 release MIR."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, reject
from dsa_native_mir import blocks, body, check
from prepare_batching import prepare_modules


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def bindings(mir):
    """Recognize just the reviewed basic blocks. The loop summaries are trusted."""
    def method(signature):
        # Select a unique definition, even when a trait and an inherent method
        # would otherwise have the same printed MIR signature.
        suffix = re.escape(signature) + r"(?= \{)"
        site, = re.findall(r"^fn <impl at ([^>\n]+)>::" + suffix, mir, re.M)
        if not site.replace("\\", "/").startswith("crates/shake/src/lib.rs:"):
            raise ValueError(f"Unexpected SHAKE implementation site: {site}")
        return body(mir, re.escape(f"fn <impl at {site}>::") + suffix)

    def rate(name):
        values = re.findall(r"^const " + name + r"::\{constant#0\}: usize = const (\d+)_usize;$",
                            mir, re.M)
        value, = values
        return value

    def table(name, ty, count):
        init = body(mir, rf"const {name}: \[{ty}; {count}\] =")
        values = re.findall(r"const (\d+)_" + ty, init)
        if len(values) != count:
            raise ValueError(f"Unexpected {name} length")
        check(init, "_0 = [" + ", ".join(f"const {v}_{ty}" for v in values) + "];")
        return ", ".join(values)

    check(method("default() -> Shake<RATE>"), """
_1 = [const 0_u64; 25];
_0 = Shake::<RATE> { state: move _1, pos: const 0_usize };
""")
    for ty in ("Shake", "ShakeReader"):
        check(method(f"clone(_1: &{ty}<RATE>) -> {ty}<RATE>"), "_0 = copy (*_1);")

    final = blocks(method("finalize_xof(_1: Shake<RATE>) -> ShakeReader<RATE>"))
    suffix, = re.findall(r"_2 = Shl\(const (\d+)_u64, move _3\);", final)
    marker, = re.findall(r"\[_9\], const (\d+)_u64\);", final)
    # Both data-dependent lane accesses and all exits must match, including
    # the deferred first permutation (pos = RATE).
    if final != f"""bb0: {{
_5 = copy (_1.1: usize);
_4 = Rem(move _5, const 8_usize);
_3 = Mul(const 8_usize, move _4);
_2 = Shl(const {suffix}_u64, move _3);
_7 = copy (_1.1: usize);
_6 = Div(move _7, const 8_usize);
_8 = Lt(copy _6, const 25_usize);
assert(move _8, "index out of bounds: the length is {{}} but the index is {{}}", const 25_usize, copy _6) -> [success: bb1, unwind: bb4];
}}
bb1: {{
(_1.0: [u64; 25])[_6] = BitXor(copy (_1.0: [u64; 25])[_6], move _2);
_10 = Div(const RATE, const 8_usize);
_9 = Sub(move _10, const 1_usize);
_11 = Lt(copy _9, const 25_usize);
assert(move _11, "index out of bounds: the length is {{}} but the index is {{}}", const 25_usize, copy _9) -> [success: bb2, unwind: bb4];
}}
bb2: {{
(_1.0: [u64; 25])[_9] = BitXor(copy (_1.0: [u64; 25])[_9], const {marker}_u64);
_12 = copy (_1.0: [u64; 25]);
_0 = ShakeReader::<RATE> {{ state: move _12, pos: const RATE }};
drop(_1) -> [return: bb3, unwind continue];
}}
bb3: {{
return;
}}
bb4 (cleanup): {{
drop(_1) -> [return: bb5, unwind terminate(cleanup)];
}}
bb5 (cleanup): {{
resume;
}}""":
        raise ValueError("Unexpected SHAKE finalize_xof basic blocks")

    # Fail closed on any drift of the reviewed compiler-specific loop bodies.
    loops = {
        "update": (blocks(method("update(_1: &mut Shake<RATE>, _2: &[u8]) -> ()")),
                   "1b32ca1c1f7064e1f18839aa22b668bf858f2107f57489648ccd4f83b24eb48f"),
        "read": (blocks(method("read(_1: &mut ShakeReader<RATE>, _2: &mut [u8]) -> ()")),
                 "e5de7b11fd9bde8eec08d5993c992f13e2cb8694cd6258fd33e5d603dbdf2e00"),
        "permute": (blocks(body(mir, r"fn permute\(_1: &mut \[u64; 25\]\) -> \(\)")),
                    "a643e62a2c5e4f96bab79debc1a32256f75906bc7875aca0c772544bb6a12a9b"),
    }
    for name, (instructions, expected) in loops.items():
        if digest(instructions) != expected:
            raise ValueError(f"Review {name} basic blocks and its Lean summary:\n{instructions}")

    def increments(name):
        return re.findall(r"\(\(\*_1\).1: usize\) = Add\(copy \(\(\*_1\).1: usize\), const (\d+)_usize\);",
                          loops[name][0])

    x, y = re.findall(r"_(?:56|57) = Mul\(const (\d+)_usize, copy _\d+\);", loops["permute"][0])
    update_word, update_byte = increments("update")
    read_byte, read_word = increments("read")
    return f"""module
public import LeanCrypto.Shake
@[expose] public section
namespace SharedShake.Rust
open LeanCrypto LeanCrypto.Shake

def rateIn : Mode → Nat
  | .shake128 => {rate("Shake128")}
  | .shake256 => {rate("Shake256")}

def rateOut : Mode → Nat
  | .shake128 => {rate("Shake128Reader")}
  | .shake256 => {rate("Shake256Reader")}

def destination (x y : Nat) := y + 5 * (({x} * x + {y} * y) % 5)
def rounds : List UInt64 := [{table("ROUND_CONSTANTS", "u64", 24)}]
def rotations : List UInt64 := [{table("ROTATIONS", "u32", 25)}]

def empty : Absorber := ⟨fun _ => 0, 0⟩
def clone (a : Absorber) := a
def steps := ({update_byte}, {update_word}, {read_byte}, {read_word})

abbrev Words := Fin 25 → UInt64

def xorLane (s : Words) (lane : Nat) (mask : UInt64) : Words :=
  fun i => if i.val = lane then s i ^^^ mask else s i

def suffix : UInt64 := {suffix}
def marker : UInt64 := {marker}

def finalize (m : Mode) (s : Words) (pos : Nat) : Words × Nat :=
  let t := xorLane s (pos / 8) (suffix <<< UInt64.ofNat (8 * (pos % 8)))
  (xorLane t (rateIn m / 8 - 1) marker, rateIn m)

end SharedShake.Rust
"""


def snapshot():
    files = [ROOT / "Cargo.toml", ROOT / "Cargo.lock", ROOT / "crates/shake/Cargo.toml",
             *sorted((ROOT / "crates/shake/src").rglob("*.rs")),
             FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "ethlib.json",
             FORMAL / "Batching/Keccak.lean", *sorted((FORMAL / "SharedShake").glob("*.lean")),
             *(FORMAL / f"LeanCrypto/{name}.lean" for name in ("Audit", "Bytes", "Hash", "Shake")),
             Path(__file__).resolve(), ROOT / "scripts/check_lean_library.py",
             ROOT / "scripts/dsa_native_mir.py", ROOT / "scripts/prepare_batching.py"]
    hashes = {}
    for path in files:
        if path.suffix == ".lean":
            check_proof(path, path.read_bytes())
        hashes[path.relative_to(ROOT).as_posix()] = digest(path.read_text(encoding="utf-8"))
    return hashes


def main():
    before = snapshot()
    lean = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip()
    pin = json.loads((FORMAL / "ethlib.json").read_text(encoding="utf-8"))
    if (pin["repository"] != "ethereum/EthLib" or
            pin["toolchain"] != (FORMAL / "lean-toolchain").read_text().strip() or
            not lean.startswith("Lean (version " + pin["toolchain"].split(":v")[1] + ",")):
        raise ValueError("Unexpected Lean or EthLib version")
    prepare_modules(pin["repository"], pin, offline=False)
    subprocess.run(["lake", "build", "LeanCrypto", "Batching"], cwd=FORMAL, check=True)

    logs = FORMAL / ".cache/library-evidence" / f"shake-{time.time_ns()}"
    (logs / "SharedShake").mkdir(parents=True)
    mir = logs / "shake.mir"
    subprocess.run(["cargo", "+1.97.1", "rustc", "--release", "--locked", "--lib",
                    "-p", "lean-shake", "--", f"--emit=mir={mir}"], cwd=ROOT, check=True)
    source = mir.read_text(encoding="utf-8")
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    generated = logs / "SharedShake/Rust.lean"
    proof = FORMAL / "SharedShake/Contracts.lean"
    audit = FORMAL / "SharedShake/Audit.lean"
    command = ["lean", "-DwarningAsError=true"]

    def compile_module(path, root):
        out = logs / "SharedShake" / path.with_suffix(".olean").name
        subprocess.run([*command, "-R", root, "-o", out, path], cwd=FORMAL, env=env, check=True)

    # Mutate compiler output. Lean checks translated rates and padding;
    # unexpected loop bodies must be rejected by the translator itself.
    rate = "const Shake128::{constant#0}: usize = const 168_usize;"
    for name, site, replacement in [
        ("Rate", rate, rate.replace("168", "136")),
        ("Suffix", "_2 = Shl(const 31_u64", "_2 = Shl(const 1_u64"),
    ]:
        generated.write_text(bindings(mutate(source, site, replacement)), encoding="utf-8")
        compile_module(generated, logs)
        reject(proof, "is false", logs / f"negative{name}.log", FORMAL, env)
    controls = [
        ("lane order", "permute", "_56 = Mul(const 2_usize", "_56 = Mul(const 3_usize"),
        ("reader offset", "read", "_15 = Add(copy _15, const 1_usize)", "_15 = Add(copy _15, const 2_usize)"),
    ]
    for name, routine, site, replacement in controls:
        changed = mutate(source, site, replacement)
        try:
            bindings(changed)
        except ValueError as error:
            if not str(error).startswith(f"Review {routine} basic blocks"):
                raise
        else:
            raise ValueError(f"Accepted changed {name}")

    generated.write_text(bindings(source), encoding="utf-8")
    compile_module(generated, logs)
    compile_module(proof, FORMAL)
    subprocess.run([*command, "--run", audit], cwd=FORMAL, env=env, check=True)
    audit_controls(audit.read_text(encoding="utf-8"), "SharedShake", logs, FORMAL, env)
    if before != snapshot():
        raise RuntimeError("SHAKE inputs changed during checking")
    rustc = subprocess.check_output(["rustc", "+1.97.1", "-vV"], cwd=ROOT, text=True)
    evidence = {"lean": lean, "rustc": rustc, "sources": before, "mir": digest(source),
                "bindings": digest(generated.read_text(encoding="utf-8")),
                "scope": "lean-shake release MIR, trusted loop summaries and permutation",
                "rejected": ["rate", "suffix", "missing contract", "injected assumption", *[c[0] for c in controls]]}
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs / "evidence.json")


if __name__ == "__main__":
    main()

"""Check the four-message short-input Keccak backend against the pinned EthLib model."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, reject
from prepare_batching import prepare_modules

KERNEL = "crates/sphincs/src/hash/avx512.rs"
DISPATCH = "crates/sphincs/src/hash/dispatch.rs"
FALLBACK = "crates/sphincs/src/hash/batch.rs"
LANES = "crates/keccak-lanes/src/lib.rs"
PINS = {
    FALLBACK: "90ccb914dfb76823bb4aa14afb7ed4e25e08b5cad1db648a1a96db61e34e1d9e",
    LANES: "62743f85a81c4c08936225afadf5f1494576011235c46c6b37ea825d2d78444d",
    "crates/keccak/src/batch.rs": "dec9a95c9b17bb8205758c299e41755b25da2bc50b3469a55352b4e02cd7aa7c",
    KERNEL: "eec1f83e931ef9b36668f65c051f5ae70f9f9ecd48601531ea560ab7a24143bc",
    DISPATCH: "373927a37f821205a5164fc0d1c7f99398adee13c12ddd5b55336c6c748af8b5",
    "crates/sphincs/src/hash/fast_batch.rs": "3f2fa733465c0624dbe6935add67620038226702b3b57b25883b5505abef7188",
    "crates/keccak/src/lib.rs": "55c58277ecafd6c1a5f05022d07f2bb67e129efc8f095dbc6fc5706fb8ee334b",
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def translate(sources):
    """Lower the pinned scalar expressions in each component of the vector round."""
    source = sources[KERNEL]
    dispatch = sources[DISPATCH]
    facade = sources["crates/keccak/src/lib.rs"]
    fast = sources["crates/sphincs/src/hash/fast_batch.rs"]
    lanes = sources[LANES]
    fallback = sources[FALLBACK]
    node, = re.findall(r"node_bytes == (\d+)", dispatch)
    outer_width, = re.findall(r"BATCH_WIDTH: usize = (\d+)", facade)
    widths = re.findall(r"const WIDTH: usize = (\d+)", fallback)
    if len(widths) != 2 or widths != re.findall(r"const WIDTH: usize = (\d+)", lanes):
        raise ValueError("fallback widths differ")
    for path in (dispatch, facade):
        if 'cpufeatures::new!(avx512_available, "avx2", "avx512f", "avx512vl");' not in path:
            raise ValueError("missing detector feature")
    for path, name, limit in ((fast, "fallback", "WIDTH"), (facade, "batch", "BATCH_WIDTH")):
        loop = (f"let mut start = 0; while start < {limit} {{ "
                "let group = core::array::from_fn(|i| inputs[start + i]); "
                f"let hashes = {name}::hash(group); "
                f"output[start..start + {name}::WIDTH].copy_from_slice(&hashes); "
                f"start += {name}::WIDTH; }} output")
        if loop not in " ".join(path.split()):
            raise ValueError("unexpected fallback grouping")
    native = (f'node_bytes == {node} && !cfg!(all( target_feature = "avx2", '
              'target_feature = "avx512f", target_feature = "avx512vl" ))')
    if (native not in " ".join(dispatch.split()) or
            "if dispatch::wide_batches(NODE_BYTES) { 4 } else { fallback::WIDTH }" not in " ".join(fast.split()) or
            "fn batch_uses_avx512() -> bool { avx512_available::get() }" not in " ".join(facade.split()) or
            "wide_batches(node_bytes) && avx512_available::get()" not in dispatch or
            "if dispatch::uses_avx512(NODE_BYTES)" not in fast or
            "if batch_uses_avx512()" not in facade):
        raise ValueError("unexpected dispatch guard")

    def numbers(pattern, count):
        values = re.findall(pattern, source)
        if len(values) != count:
            raise ValueError(f"expected {count} matches for {pattern}")
        return values

    constants = numbers(r"\n    (0x[0-9a-f]{16}),", 24)
    outer, inner, chi = numbers(r"ternarylogic_epi64::<(0x[0-9a-f]+)>", 3)
    first, last = numbers(r"round!\(ROUND_CONSTANTS\[(\d+)\]\);", 2)
    (start, stop), = numbers(r"let mut i = (\d+);\s+while i < (\d+) \{\s+round!", 1)
    schedule = [first, *map(str, range(int(start), int(stop))), last]
    rate, = numbers(r"assert!\(N < (\d+)\)", 1)
    suffix, = numbers(r"bytes\[N % 8\] = (0x[0-9a-f]+);", 1)
    final, = numbers(r"state\[(\d+)\] = _mm256_or_si256", 1)
    order = numbers(r"from_le_bytes\(inputs\[(\d+)\]", 4)

    # The independent crate uses the same scalar operands with wide::Word.
    # Check that both spellings give the same round before sharing its proof.
    portable_constants = re.findall(r"\n    (0x[0-9a-f]{16}),", lanes)
    portable_rotations = []
    fallback_source = re.findall(r"lane!\((\d+)\)", fallback)
    fallback_chi = re.findall(r"chi!\((\d+)\)", fallback)
    for path in (fallback, sources["crates/keccak/src/batch.rs"]):
        if ("RATE_LANES: usize = 17;" not in path or
                f"bytes[N % 8] = {suffix};" not in path or
                "state[RATE_LANES - 1] |= Word::new([1 << 63; WIDTH]);" not in path):
            raise ValueError("unexpected portable padding")
    if ("ROUNDS: usize = 24;" not in fallback or
            "state[0] ^= Word::new([constant; WIDTH]);" not in fallback or
            "b0 ^ (!b1 & b2) ^ Word::new([constant; WIDTH])" not in lanes):
        raise ValueError("unexpected portable iota")
    lines = []
    for dest, slots in numbers(r"let c(\d+) = xor5!\(([^;]+)\);", 5):
        refs = re.findall(r"state\[(\d+)\]", slots)
        parity = " ^ ".join(f"state[{i}]" for i in refs)
        if len(refs) != 5 or f"let c{dest} = {parity};" not in lanes:
            raise ValueError(slots)
        lines.append(f"let c{dest} := " + " ^^^ ".join(f"s {i} j" for i in refs))
    for dest, left, right, shift in numbers(
            r"let d(\d+) = _mm256_xor_si256\(c(\d+), rol!\(c(\d+), (\d+)\)\);", 5):
        if f"let d{dest} = c{left} ^ rotate::<{shift}>(c{right});" not in lanes:
            raise ValueError("portable theta differs")
        lines.append(f"let d{dest} := c{left} ^^^ Keccak.rotl c{right} {shift}")
    rotations = []
    for dest, src, delta, shift in numbers(
            r"let b(\d+) = (?:rol!\()?_mm256_xor_si256\(state\[(\d+)\], d(\d+)\)(?:, (\d+)\))?;", 25):
        operand = rf"state\[{src}\] \^ d{delta}"
        pattern = rf"rotate::<(\d+)>\({operand}\)" if shift else operand
        match = re.search(rf"let b{dest} = {pattern};", lanes)
        if not match:
            raise ValueError("portable rho/pi operands differ")
        portable_rotations.append(match[1] if shift else "0")
        rotations.append(shift or "0")
        lines.append(f"let b{dest} := Keccak.rotl (s {src} j ^^^ d{delta}) offsets[{dest}]")
    triples = numbers(r"chi!\(b(\d+), b(\d+), b(\d+)\)", 25)
    if triples != re.findall(r"b(\d+) \^ \(!b(\d+) & b(\d+)\)", lanes):
        raise ValueError("portable chi differs")
    row = [f"(b{a} ^^^ (~~~b{b} &&& b{c}))" for a, b, c in triples]
    row[0] += " ^^^ rc"
    lines.append("let out : Vector UInt64 25 := #v[" + ", ".join(row) + "]")
    return f"""module
public import Batching.Keccak
@[expose] public section
namespace FastKeccak.Rust
open Batching.KeccakModel EthLib.Cryptography.Hash
def constants : Vector UInt64 24 := #v[{", ".join(constants)}]
def rotations : Vector UInt64 25 := #v[{", ".join(rotations)}]
def fallbackSource : Vector Nat 25 := #v[{", ".join(fallback_source)}]
def fallbackChi : List Nat := [{", ".join(fallback_chi)}]
def portableConstants : Vector UInt64 24 := #v[{", ".join(portable_constants)}]
def portableRotations : Vector UInt64 25 := #v[{", ".join(portable_rotations)}]
def schedule : List (Fin 24) := [{", ".join(schedule)}]
def truth : Nat × Nat × Nat := ({outer}, {inner}, {chi})
def rate : Nat := {rate}
def nodeSize : Nat := {node}
def fallbackWidths : Nat × Nat := ({widths[0]}, {widths[1]})
def outerWidth : Nat := {outer_width}
def suffix : UInt8 := {suffix}
def finalWord : Nat := {final}
def messages : Vector (Fin 4) 4 := #v[{", ".join(order)}]

def round (offsets : Vector UInt64 25) (rc : UInt64) (s : State 4) : State 4 := fun i j =>
  {chr(10).join("  " + line for line in lines).lstrip()}
  out[i]
end FastKeccak.Rust
"""


def main():
    sources = {name: (ROOT / name).read_text(encoding="utf-8") for name in PINS}
    if {name: sha(s) for name, s in sources.items()} != PINS:
        raise ValueError("review the changed Rust kernel or dispatch before translating")
    pin = json.loads((FORMAL / "ethlib.json").read_text(encoding="utf-8"))
    if pin["repository"] != "ethereum/EthLib" or pin["toolchain"] != (FORMAL / "lean-toolchain").read_text().strip():
        raise ValueError("unexpected Keccak reference")
    prepare_modules(pin["repository"], pin, offline=False)
    subprocess.run(["lake", "build", "Batching", "LeanCrypto.Audit"], cwd=FORMAL, check=True)
    logs = FORMAL / ".cache/library-evidence" / f"fast-keccak-{time.time_ns()}"
    folder = logs / "FastKeccak"
    folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    cmd = ["lean", "-DwarningAsError=true"]
    audit = FORMAL / "FastKeccak/Audit.lean"
    proof = FORMAL / "FastKeccak/Contracts.lean"
    rust = folder / "Rust.lean"
    for path in (proof, audit):
        check_proof(path, path.read_bytes())

    def compile_module(path, root):
        subprocess.run([*cmd, "-R", root, "-o", folder / path.with_suffix(".olean").name, path],
                       cwd=FORMAL, env=env, check=True)

    # Exercise the translated fields beyond the outer source pin.
    controls = [
        ("constant", KERNEL, "0x0000000000000001,", "0x0000000000000002,", "rfl"),
        ("rotation", KERNEL, "state[6], d1), 44", "state[6], d1), 45", "rfl"),
        ("ternary", KERNEL, "::<0xd2>", "::<0xd3>", "is false"),
        ("schedule", KERNEL, "while i < 23", "while i < 22", "is false"),
        ("node threshold", DISPATCH, "node_bytes == 20", "node_bytes == 18", "is false"),
        ("fallback order", FALLBACK, "lane!(0), lane!(6)", "lane!(6), lane!(0)", "is false"),
        ("portable rotation", LANES, "rotate::<44>", "rotate::<45>", "rfl"),
    ]
    for name, path, site, change, diagnostic in controls:
        changed = {**sources, path: mutate(sources[path], site, change)}
        rust.write_text(translate(changed), encoding="utf-8")
        compile_module(rust, logs)
        reject(proof, diagnostic, logs / f"{name}.log", FORMAL, env)
    rust.write_text(translate(sources), encoding="utf-8")
    compile_module(rust, logs)
    compile_module(proof, FORMAL)
    result = subprocess.check_output([*cmd, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    audit_controls(audit.read_text(encoding="utf-8"), "FastKeccak", logs, FORMAL, env)
    evidence = {
        "scope": "four-lane short-input model with trusted intrinsic and byte-loop lowering",
        "rust": PINS, "reference": pin["revision"], "audit": result.strip(),
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "checked": {p.name: sha(p.read_text(encoding="utf-8")) for p in
                    (Path(__file__), rust, proof, audit, FORMAL / "Batching/Keccak.lean",
                     FORMAL / "Batching/Constants.lean")},
        "rejected": [name for name, *_ in controls] + ["missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs)


if __name__ == "__main__":
    main()

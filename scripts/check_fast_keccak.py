"""Check the four-message short-input Keccak backend against the pinned EthLib model."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject
from prepare_batching import prepare_modules

KERNEL = "crates/sphincs/src/hash/avx512.rs"
DISPATCH = "crates/sphincs/src/hash/dispatch.rs"
FALLBACK = "crates/sphincs/src/hash/batch.rs"
LANES = "crates/keccak-lanes/src/lib.rs"
PINS = {
    "crates/sphincs/src/hash.rs": "27045c45e3a91e52ad9ec127422a9c2a4a76fa69fdb9f7f8b1dda7ba6b773227",
    "crates/sphincs/src/v160/params.rs": "b144aa49ab9f4d26c2a6249828fb6364cd98b30ab80cfb83d5e5e72144b21e61",
    FALLBACK: "90ccb914dfb76823bb4aa14afb7ed4e25e08b5cad1db648a1a96db61e34e1d9e",
    LANES: "62743f85a81c4c08936225afadf5f1494576011235c46c6b37ea825d2d78444d",
    "crates/keccak/src/batch.rs": "dec9a95c9b17bb8205758c299e41755b25da2bc50b3469a55352b4e02cd7aa7c",
    KERNEL: "eec1f83e931ef9b36668f65c051f5ae70f9f9ecd48601531ea560ab7a24143bc",
    DISPATCH: "373927a37f821205a5164fc0d1c7f99398adee13c12ddd5b55336c6c748af8b5",
    "crates/sphincs/src/hash/fast_batch.rs": "bc3184a05a5e632bcad7b56504e4c9ae2e70da6e5ff33c2d10f38dd23c572a82",
    "crates/keccak/src/lib.rs": "55c58277ecafd6c1a5f05022d07f2bb67e129efc8f095dbc6fc5706fb8ee334b",
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def require(source, fragment, diagnostic):
    code = re.sub(r"//[^\n]*", "", source)
    if " ".join(code.split()).count(" ".join(fragment.split())) != 1:
        raise ValueError(diagnostic)
    return re.findall(r"\bfn (\w+)", fragment)


def check_access(source, rate, order, suffix, final, last):
    # Match each array definition through the access and its enclosing loop.
    # The unaligned operations must use the base of the live four-word local.
    if re.findall(r"_mm256_(loadu|storeu)_si256\s*\(", source) != ["loadu", "loadu", "storeu"]:
        raise ValueError("unexpected vector accesses")
    values = " ".join(f"u64::from_le_bytes(inputs[{i}].as_chunks::<8>().0[word])," for i in order)
    kernel, = require(source, """
        #[target_feature(enable = "avx2,avx512f,avx512vl")]
        #[inline]
        pub(crate) unsafe fn hash<const N: usize>(inputs: [[u8; N]; 4]) -> [[u8; 32]; 4] {
            const { assert!(N < RATE) };
            unsafe {
                let mut state: [__m256i; 25] = [_mm256_setzero_si256(); 25];
                let mut word = 0;
                while word < N / 8 {
                    let lanes = [ VALUES ];
                    state[word] = _mm256_loadu_si256(lanes.as_ptr().cast());
                    word += 1;
                }
                let mut partial = [0u64; 4];
                let mut lane = 0;
                while lane < 4 {
                    let mut bytes = [0; 8];
                    let mut i = 0;
                    while i < N % 8 {
                        bytes[i] = inputs[lane][N / 8 * 8 + i];
                        i += 1;
                    }
                    bytes[N % 8] = SUFFIX;
                    partial[lane] = u64::from_le_bytes(bytes);
                    lane += 1;
                }
                state[N / 8] = _mm256_loadu_si256(partial.as_ptr().cast());
                state[FINAL] = _mm256_or_si256(state[FINAL], _mm256_set1_epi64x(i64::MIN));
                macro_rules! xor5 {
    """.replace("RATE", rate).replace("VALUES", values).replace("SUFFIX", suffix).replace("FINAL", final),
            "unexpected vector load")
    require(source, """
                round!(ROUND_CONSTANTS[LAST]);
                let mut output = [[0; 32]; 4];
                let mut word = 0;
                while word < 4 {
                    let mut lanes = [0u64; 4];
                    _mm256_storeu_si256(lanes.as_mut_ptr().cast(), state[word]);
                    let mut lane = 0;
                    while lane < 4 {
                        output[lane][word * 8..(word + 1) * 8].copy_from_slice(&lanes[lane].to_le_bytes());
                        lane += 1;
                    }
                    word += 1;
                }
                output
            }
        }
    """.replace("LAST", last), "unexpected vector store")
    return kernel


def translate(sources, claims=None):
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
    for path, visibility in ((fallback, "pub(crate)"), (lanes, "pub")):
        require(path, f"""
            #[cfg(not(target_feature = "avx2"))] {visibility} use wide::u64x2 as Word;
            #[cfg(target_feature = "avx2")] {visibility} use wide::u64x4 as Word;
            #[cfg(not(target_feature = "avx2"))] {visibility} const WIDTH: usize = {widths[0]};
            #[cfg(target_feature = "avx2")] {visibility} const WIDTH: usize = {widths[1]};
        """, "unexpected fallback width selection")
    require(sources["crates/keccak/src/batch.rs"], "pub(crate) use lean_keccak_lanes::WIDTH;",
            "unexpected portable width")
    require(sources["crates/sphincs/src/v160/params.rs"], "const NODE_BYTES: usize = 20;",
            "unexpected 160-v1 node size")
    require(sources["crates/sphincs/src/hash.rs"], """
        #[cfg(all( target_arch = "x86_64", target_feature = "sse2", feature = "fast-keccak" ))]
        #[path = "hash/fast_batch.rs"]
        mod batch;
    """, "unexpected signing helper configuration")
    for path in (dispatch, facade):
        require(path, 'cpufeatures::new!(avx512_available, "avx2", "avx512f", "avx512vl");',
                "missing detector feature")
    guards = require(dispatch, """
        pub(super) const fn wide_batches(node_bytes: usize) -> bool {
            node_bytes == NODE && !cfg!(all(
                target_feature = "avx2", target_feature = "avx512f", target_feature = "avx512vl"
            ))
        }
        #[inline(always)]
        pub(super) fn uses_avx512(node_bytes: usize) -> bool {
            wide_batches(node_bytes) && avx512_available::get()
        }
    """.replace("NODE", node), "unexpected dispatch guard")

    def groups(name, limit):
        return (f"let mut start = 0; while start < {limit} {{ "
                "let group = core::array::from_fn(|i| inputs[start + i]); "
                f"let hashes = {name}::hash(group); "
                f"output[start..start + {name}::WIDTH].copy_from_slice(&hashes); "
                f"start += {name}::WIDTH; }} output")

    signing, = require(fast, """
        pub(crate) const WIDTH: usize = if dispatch::wide_batches(NODE_BYTES) { 4 } else { fallback::WIDTH };
        #[inline(always)]
        #[allow(unsafe_code)]
        pub(super) fn hash<const N: usize>(inputs: [[u8; N]; WIDTH]) -> [Node; WIDTH] {
            if dispatch::uses_avx512(NODE_BYTES) {
                let inputs = core::array::from_fn(|i| inputs[i]);
                let hashes = unsafe { avx512::hash(inputs) };
                core::array::from_fn(|i| Node::from_slice(&hashes[i][..NODE_BYTES]))
            } else {
                let mut output = [Node::ZERO; WIDTH];
                GROUPS
            }
        }
    """.replace("GROUPS", groups("fallback", "WIDTH")), "unexpected node dispatch")
    require(fallback, """
        let low = state[0].to_array();
        let high = state[1].to_array();
        let tail = state[2].to_array();
        core::array::from_fn(|i| {
            let mut bytes = [0; NODE_BYTES];
            bytes[..8].copy_from_slice(&low[i].to_le_bytes());
            bytes[8..16].copy_from_slice(&high[i].to_le_bytes());
            bytes[16..].copy_from_slice(&tail[i].to_le_bytes()[..NODE_BYTES - 16]);
            Node::new(bytes)
        })
    """, "unexpected portable node truncation")
    probe, batch, portable = require(facade, """
        pub fn batch_uses_avx512() -> bool { avx512_available::get() }
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        #[inline(always)]
        #[allow(unsafe_code)]
        pub fn keccak256_batch<const N: usize>(inputs: [[u8; N]; BATCH_WIDTH]) -> [[u8; 32]; BATCH_WIDTH] {
            if batch_uses_avx512() {
                unsafe { avx512_4::hash(inputs) }
            } else {
                keccak256_batch_portable(inputs)
            }
        }
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        #[inline(always)]
        pub fn keccak256_batch_portable<const N: usize>(
            inputs: [[u8; N]; BATCH_WIDTH],
        ) -> [[u8; 32]; BATCH_WIDTH] {
            let mut output = [[0u8; 32]; BATCH_WIDTH];
            GROUPS
        }
    """.replace("GROUPS", groups("batch", "BATCH_WIDTH")), "unexpected standalone dispatch")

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

    kernel = check_access(source, rate, order, suffix, final, last)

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
    if claims is not None:
        # Only the round has checked lane operands. The surrounding portable
        # loop and the detector's implementation remain assumptions.
        lane_round, = re.findall(r"fn (\w+)\([^{}]+\) \{\s+let c0 = state\[0\]", lanes)
        claims.update((DISPATCH.removeprefix("crates/"), name, "FastKeccak.feature_guard")
                      for name in guards)
        claims.update([
            (KERNEL.removeprefix("crates/"), kernel, "FastKeccak.kernel_bytes"),
            (LANES.removeprefix("crates/"), lane_round, "FastKeccak.fused"),
            ("sphincs/src/hash/fast_batch.rs", signing, "FastKeccak.call_contracts"),
            ("keccak/src/lib.rs", probe, "FastKeccak.feature_guard"),
            ("keccak/src/lib.rs", batch, "FastKeccak.call_contracts"),
            ("keccak/src/lib.rs", portable, "FastKeccak.fallback_correct"),
        ])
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
    proofs = [FORMAL / "FastKeccak" / name for name in ("Contracts.lean", "Access.lean", "Dispatch.lean")]
    checked = [*proofs, audit, FORMAL / "Batching/Keccak.lean", FORMAL / "Batching/Constants.lean",
               FORMAL / "Batching/Bytes.lean"]
    rust = folder / "Rust.lean"
    for path in checked:
        check_proof(path, path.read_bytes())

    def compile_module(path, root):
        subprocess.run([*cmd, "-R", root, "-o", folder / path.with_suffix(".olean").name, path],
                       cwd=FORMAL, env=env, check=True)

    # Bypass the file hashes and exercise the source checks before lowering to Lean.
    source_controls = [
        ("shifted store", KERNEL, "lanes.as_mut_ptr().cast()", "lanes.as_mut_ptr().add(1).cast()",
         "unexpected vector store"),
        ("short backing array", KERNEL, "let mut partial = [0u64; 4];", "let mut partial = [0u64; 3];",
         "unexpected vector load"),
        ("missing feature", DISPATCH, '"avx512f", "avx512vl"', '"avx512f"', "missing detector feature"),
    ]
    for name, path, site, change, diagnostic in source_controls:
        changed = {**sources, path: mutate(sources[path], site, change)}
        try:
            translate(changed)
        except ValueError as error:
            if str(error) != diagnostic:
                raise
            (logs / f"{name}.log").write_text(str(error), encoding="utf-8")
            continue
        raise ValueError("accepted " + name)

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
        reject(proofs[0], diagnostic, logs / f"{name}.log", FORMAL, env)
    claims = set()
    rust.write_text(translate(sources, claims), encoding="utf-8")
    compile_module(rust, logs)
    for proof in proofs:
        compile_module(proof, FORMAL)
    result = subprocess.check_output([*cmd, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    audit_controls(audit.read_text(encoding="utf-8"), "FastKeccak", logs, FORMAL, env)
    record_bindings("FastKeccak", claims)
    evidence = {
        "scope": "four-lane short-input accesses and dispatch under intrinsic and detector assumptions",
        "rust": PINS, "reference": pin["revision"], "audit": result.strip(),
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "checked": {p.name: sha(p.read_text(encoding="utf-8")) for p in (Path(__file__), rust, *checked)},
        "rejected": [name for name, *_ in source_controls + controls] + ["missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs)


if __name__ == "__main__":
    main()

"""Check scalar and assembly Keccak-256 wrappers against the pinned EthLib sponge."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject
from prepare_batching import prepare_modules

PINS = {
    "lib.rs": "55c58277ecafd6c1a5f05022d07f2bb67e129efc8f095dbc6fc5706fb8ee334b",
    "asm.rs": "0035a6bf171cbef42b8221942cc55fea1a0d130a29818b81ee11a79d1aeb0092",
    "scalar.rs": "27c2b5ce8f25264080f6ffd0f4d78a8ae94404c32cf7da11ff7a5dd673ed8312",
}


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def translate(src, claims=None):
    def require(source, fragment, witness=None):
        if " ".join(source.split()).count(" ".join(fragment.split())) != 1:
            raise ValueError("unsupported Keccak operation: " + fragment.strip())
        if witness and claims is not None:
            file, theorem = witness
            method, = re.findall(r"\bfn (\w+)", fragment)
            claims.add(("keccak/src/" + file, method, "KeccakStream." + theorem))

    lib, asm, scalar = (src[p] for p in ("lib.rs", "asm.rs", "scalar.rs"))
    require(lib, "pub fn keccak256(input: impl AsRef<[u8]>) -> [u8; 32] { hash_with(input.as_ref(), scalar::permute) }",
            ("lib.rs", "scalar"))
    require(lib, 'pub fn keccak256_asm(input: impl AsRef<[u8]>) -> [u8; 32] { asm::hash(input.as_ref()) }',
            ("lib.rs", "asm_eq"))
    rate, = re.findall(r"const RATE: usize = (\d+);", lib)
    asm_rate, = re.findall(r"const RATE: usize = (\d+);", asm)
    suffix, = re.findall(r"last\[tail.len\(\) % 8\] = (\d+);", lib)
    asm_suffix, = re.findall(r"block\[remaining\] = (0x[0-9a-f]+);", asm)
    require(lib, """
        fn hash_with(input: &[u8], permute: impl Fn(&mut [u64; 25])) -> [u8; 32] {
        let mut state = [0u64; 25];
        let mut blocks = input.chunks_exact(RATE);
        for block in &mut blocks {
            for (lane, bytes) in state.iter_mut().zip(block.as_chunks::<8>().0) {
                *lane ^= u64::from_le_bytes(*bytes);
            }
            permute(&mut state);
        }
        let tail = blocks.remainder();
        for (lane, bytes) in state.iter_mut().zip(tail.as_chunks::<8>().0) {
            *lane ^= u64::from_le_bytes(*bytes);
        }
        let at = tail.len() / 8;
        let mut last = [0u8; 8];
        last[..tail.len() % 8].copy_from_slice(tail.as_chunks::<8>().1);
        last[tail.len() % 8] = SUFFIX;
        state[at] ^= u64::from_le_bytes(last);
        state[16] ^= 1 << 63;
        permute(&mut state);
        let mut output = [0; 32];
        for (bytes, lane) in output.as_chunks_mut::<8>().0.iter_mut().zip(state) {
            *bytes = lane.to_le_bytes();
        }
        output
    """.replace("SUFFIX", suffix), ("lib.rs", "scalar"))
    require(re.sub(r"//[^\n]*", "", asm), """
        pub(crate) fn hash(input: &[u8]) -> [u8; 32] {
        let mut state = [0u64; 25];
        let remaining = if input.len() >= RATE {
            sha3_asm::sha3_absorb(&mut state, input, RATE)
        } else { input.len() };
        let mut block = [0u8; RATE];
        block[..remaining].copy_from_slice(&input[input.len() - remaining..]);
        block[remaining] = SUFFIX;
        block[RATE - 1] |= 0x80;
        let remaining = sha3_asm::sha3_absorb(&mut state, &block, RATE);
        debug_assert_eq!(remaining, 0);
        let mut output = [0u8; 32];
        for (bytes, lane) in output.chunks_exact_mut(8).zip(&state) {
            bytes.copy_from_slice(&lane.to_le_bytes());
        }
        output
    """.replace("SUFFIX", asm_suffix), ("asm.rs", "asm_eq"))
    constants = re.findall(r"(0x[0-9a-f]{16}),", scalar)
    require(scalar, "for rc in ROUND_CONSTANTS {")
    require(scalar, "pub(crate) fn permute(state: &mut [u64; 25]) { let [ " +
            ", ".join(f"mut a{i}" for i in range(25)) + ", ] = *state;", ("scalar.rs", "permute_eq"))
    require(scalar, "*state = [ " + ", ".join(f"a{i}" for i in range(25)) + ", ];")
    require(scalar, "($d:ident; $($lane:ident),+) => { $($lane ^= $d;)+ };")
    require(scalar, "let next = $lane; $lane = previous.rotate_left($rotation); previous = next;")
    require(scalar, """let (a, b, c, d, e) = ($a, $b, $c, $d, $e);
        $a = a ^ (!b & c); $b = b ^ (!c & d); $c = c ^ (!d & e);
        $d = d ^ (!e & a); $e = e ^ (!a & b);""")
    require(scalar, "a0 ^= rc;")
    lines = []
    for dest, expr in re.findall(r"let (c\d) = ([a0-9^ ]+);", scalar):
        lines.append(f"let {dest} := " + " ^^^ ".join("s." + x for x in expr.split(" ^ ")))
    for dest, l, r, n in re.findall(r"let (d\d) = (c\d) \^ (c\d)\.rotate_left\((\d+)\);", scalar):
        lines.append(f"let {dest} := {l} ^^^ rotl {r} {n}")
    for delta, group in re.findall(r"theta!\((d\d); ([a0-9, ]+)\);", scalar):
        for lane in group.split(", "):
            lines.append(f"let {lane} := s.{lane} ^^^ {delta}")
    # Interpret the old value saved by each rho_pi! before the overwrite.
    previous, = re.findall(r"let mut previous = (a\d+);", scalar)
    moves = re.findall(r"rho_pi!\((a\d+), (\d+)\);", scalar)
    end, = re.findall(r"(a\d+) = previous.rotate_left\((\d+)\);", scalar)
    cycle = " ".join(f"rho_pi!({dest}, {shift});" for dest, shift in moves)
    require(scalar, f"{cycle} {end[0]} = previous.rotate_left({end[1]});")
    lines.append("let b0 := a0")
    for dest, shift in [*moves, end]:
        lines.append(f"let b{dest[1:]} := rotl {previous} {shift}")
        previous = dest
    if sorted(int(d[1:]) for d, _ in [*moves, end]) != list(range(1, 25)):
        raise ValueError("incomplete rho/pi cycle")
    lanes = {}
    for row in re.findall(r"chi!\(([a0-9, ]+)\);", scalar):
        xs = ["b" + x[1:] for x in row.split(", ")]
        for a, b, c in zip(xs, xs[1:] + xs[:1], xs[2:] + xs[:2]):
            lanes[a] = f"({a} ^^^ (~~~{b} &&& {c}))"
    lanes["b0"] += " ^^^ constants[ir]"
    lines.append("⟨" + ", ".join(lanes[f"b{i}"] for i in range(25)) + "⟩")
    step = "\n  ".join(lines)
    return f"""module
public import Batching.Keccak
@[expose] public section
namespace KeccakStream.Rust
open EthLib.Cryptography.Hash.Keccak
def rates : Nat × Nat := ({rate}, {asm_rate})
def suffix : UInt8 := {suffix}
def asmSuffix : UInt8 := {asm_suffix}
def constants : Vector UInt64 24 := #v[{", ".join(constants)}]
def step (s : State) (ir : Fin 24) : State :=
  {step}
end KeccakStream.Rust
"""


def main():
    sources = {name: (ROOT / "crates/keccak/src" / name).read_text(encoding="utf-8") for name in PINS}
    if {name: digest(text) for name, text in sources.items()} != PINS:
        raise ValueError("review changed Keccak sources before translating")
    pin = json.loads((FORMAL / "ethlib.json").read_text(encoding="utf-8"))
    if pin["repository"] != "ethereum/EthLib" or pin["toolchain"] != (FORMAL / "lean-toolchain").read_text().strip():
        raise ValueError("unexpected Keccak reference")
    prepare_modules(pin["repository"], pin, offline=False)
    subprocess.run(["lake", "build", "Batching", "LeanCrypto.Audit"], cwd=FORMAL, check=True)
    logs = FORMAL / ".cache/library-evidence" / f"keccak-stream-{time.time_ns()}"
    folder = logs / "KeccakStream"
    folder.mkdir(parents=True)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")]))
    cmd = ["lean", "-DwarningAsError=true"]
    rust = folder / "Rust.lean"
    proof = FORMAL / "KeccakStream/Contracts.lean"
    audit = FORMAL / "KeccakStream/Audit.lean"
    inputs = [proof, audit, FORMAL / "Batching/Bytes.lean", FORMAL / "Batching/Keccak.lean",
              FORMAL / "Batching/Constants.lean"]
    for p in inputs:
        check_proof(p, p.read_bytes())

    def generate(src, claims=None):
        rust.write_text(translate(src, claims), encoding="utf-8")
        subprocess.run([*cmd, "-R", logs, "-o", rust.with_suffix(".olean"), rust],
                       cwd=FORMAL, env=env, check=True)

    controls = [
        ("delimiter", "lib.rs", "last[tail.len() % 8] = 1;", "last[tail.len() % 8] = 6;", "is false"),
        ("assembly delimiter", "asm.rs", "block[remaining] = 0x01;", "block[remaining] = 0x06;", "is false"),
        ("rotation", "scalar.rs", "rho_pi!(a10, 1)", "rho_pi!(a10, 2)", "rfl"),
        ("early overwrite", "scalar.rs", "rho_pi!(a6, 20);\n        a1 = previous.rotate_left(44);",
         "a1 = previous.rotate_left(44);\n        rho_pi!(a6, 20);", None),
        ("missing final block", "lib.rs", "state[16] ^= 1 << 63;\n    permute(&mut state);",
         "state[16] ^= 1 << 63;", None),
        ("missing assembly block", "asm.rs", "sha3_asm::sha3_absorb(&mut state, &block, RATE)", "0", None),
    ]
    for name, path, site, replacement, diagnostic in controls:
        changed = sources | {path: mutate(sources[path], site, replacement)}
        log = logs / (name + ".log")
        if diagnostic is None:
            try:
                translate(changed)
            except ValueError as error:
                if not str(error).startswith("unsupported Keccak operation"):
                    raise
                log.write_text(str(error), encoding="utf-8")
                continue
            raise ValueError("accepted " + name)
        generate(changed)
        reject(proof, diagnostic, log, FORMAL, env)
    claims = set()
    generate(sources, claims)
    subprocess.run([*cmd, "-R", FORMAL, "-o", folder / "Contracts.olean", proof],
                   cwd=FORMAL, env=env, check=True)
    result = subprocess.check_output([*cmd, "--run", audit], cwd=FORMAL, env=env, text=True)
    print(result.strip())
    audit_controls(audit.read_text(encoding="utf-8"), "KeccakStream", logs, FORMAL, env)
    record_bindings("KeccakStream", claims)
    evidence = {
        "scope": "arbitrary input, scalar Rust and assembly wrapper under AssemblyContract",
        "rust": PINS, "reference": pin["revision"], "audit": result.strip(),
        "lean": subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip(),
        "checked": {p.name: digest(p.read_text(encoding="utf-8")) for p in [Path(__file__), rust, *inputs]},
        "rejected": [name for name, *_ in controls] + ["missing theorem", "injected assumption"],
    }
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs)


if __name__ == "__main__":
    main()

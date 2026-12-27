"""Translate the complete interleaved Keccak kernel under componentwise Word semantics."""
import re

from check_lean_library import FORMAL, ROOT, mutate, reject

LANES = "keccak-lanes/src/lib.rs"


def translate(source, claims=None):
    # Consume the entire module. Only the numeric operands marked @ or % are
    # variable, so extra assignments or cross-component shuffles fail closed.
    code = " ".join(re.sub(r"//[^\n]*", "", source).split())

    def take(pattern, step):
        nonlocal code
        shape = re.escape(" ".join(pattern.split())).replace("@", r"([0-9]+)").replace("%", r"(0x[0-9a-f]{16})")
        match = re.match(shape + r"(?: |$)", code)
        if not match:
            raise ValueError("Unexpected Keccak lanes " + step)
        code = code[match.end():]
        return match.groups()

    sse, avx, pair, quad = take("""
        #![no_std] #![forbid(unsafe_code)]
        #![cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        #[cfg(not(target_feature = "avx2"))] pub use wide::u64x@ as Word;
        #[cfg(target_feature = "avx2")] pub use wide::u64x@ as Word;
        #[cfg(not(target_feature = "avx2"))] pub const WIDTH: usize = @;
        #[cfg(target_feature = "avx2")] pub const WIDTH: usize = @;
        const STATE_LANES: usize = 25;
    """, "configuration")
    constants = take("const ROUND_CONSTANTS: [u64; 24] = [ " + "%, " * 24 + "];", "constants")
    take("""
        #[inline(always)] fn rotate<const N: i32>(word: Word) -> Word {
            if N == 0 { word } else { (word << N as u32) | (word >> (64 - N) as u32) }
        }
    """, "rotate")
    take("#[inline(always)] fn round(state: &mut [Word; STATE_LANES], constant: u64) {", "round")
    lines = []
    for x in range(5):
        refs = range(x, 25, 5)
        take(f"let c{x} = " + " ^ ".join(f"state[{i}]" for i in refs) + ";", "parity")
        lines.append(f"let c{x} := " + " ^^^ ".join(f"s {i} j" for i in refs))
    for x in range(5):
        left, right = (x + 4) % 5, (x + 1) % 5
        take(f"let d{x} = c{left} ^ rotate::<1>(c{right});", "theta")
        lines.append(f"let d{x} := c{left} ^^^ rotate c{right} 1")
    # The unshifted word is exactly the N = 0 branch of rotate.
    take("let b0 = state[0] ^ d0;", "rho/pi")
    shifts = ["0"]
    lines.append("let b0 := rotate (s 0 j ^^^ d0) (offset 0)")
    for i in range(1, 25):
        shift, src, delta = take(f"let b{i} = rotate::<@>(state[@] ^ d@);", "rho/pi")
        # Out-of-range Fin literals would otherwise silently wrap in Lean.
        if int(shift) >= 64 or int(src) >= 25 or int(delta) >= 5:
            raise ValueError("Unexpected Keccak lanes index")
        shifts.append(shift)
        lines.append(f"let b{i} := rotate (s {src} j ^^^ d{delta}) (offset {i})")
    take("*state = [", "assignment")
    row = []
    for i in range(25):
        a, b, c = (i // 5 * 5 + (i + k) % 5 for k in range(3))
        take(f"b{a} ^ (!b{b} & b{c})" + (" ^ Word::new([constant; WIDTH])" if i == 0 else "") + ",",
             "chi/iota")
        row.append(f"(b{a} ^^^ (~~~b{b} &&& b{c}))" + (" ^^^ rc" if i == 0 else ""))
    first, start, end, last = map(int, take("""
        ]; }
        pub fn permute(state: &mut [Word; STATE_LANES]) {
            round(state, ROUND_CONSTANTS[@]);
            let mut i = @;
            while i < ROUND_CONSTANTS.len() - @ {
                round(state, ROUND_CONSTANTS[i]); i += 1;
            }
            round(state, ROUND_CONSTANTS[@]);
        }
    """, "schedule"))
    if code or first >= 24 or last >= 24 or end > 24 or start > 24:
        raise ValueError("Unexpected Keccak lanes schedule")
    order = [first, *range(start, len(constants) - end), last]
    if claims is not None:
        claims.update((LANES, name, "SharedShake.Lanes." + witness) for name, witness in [
            ("rotate", "rotate_eq"), ("round", "round_project"), ("permute", "permutation")])
    return f"""module
public import Batching.Constants
@[expose] public section
namespace SharedShake.LaneRust
open Batching.KeccakModel
def wordWidth (avx2 : Bool) : Nat := if avx2 then {avx} else {sse}
def width (avx2 : Bool) : Nat := if avx2 then {quad} else {pair}
def constants : Vector UInt64 24 := #v[{", ".join(constants)}]
def schedule : List (Fin 24) := [{", ".join(map(str, order))}]
def offset (i : Fin 25) : Fin 64 := (#v[{", ".join(shifts)}] : Vector (Fin 64) 25)[i]
def round {{w : Nat}} (rotate : UInt64 → Fin 64 → UInt64) (offset : Fin 25 → Fin 64)
    (rc : UInt64) (s : State w) : State w :=
  fun i j =>
    {(chr(10) + "    ").join(lines)}
    let output : Vector UInt64 25 := #v[{", ".join(row)}]
    output[i]
end SharedShake.LaneRust
"""


def check_lanes(logs, claims, compile_module, env):
    source = (ROOT / "crates" / LANES).read_text(encoding="utf-8")
    generated = logs / "SharedShake/LaneRust.lean"
    proof = FORMAL / "SharedShake/Lanes.lean"
    rejected = []
    # Run directly on source, with no comparison to a file digest.
    for name, step, site, change in [
        ("laneRotate", "rotate", "(64 - N)", "(63 - N)"),
        ("laneOutput", "chi/iota", "b1 ^ (!b2 & b3),\n        b2 ^ (!b3 & b4),",
         "b2 ^ (!b3 & b4),\n        b1 ^ (!b2 & b3),"),
    ]:
        try:
            translate(mutate(source, site, change))
        except ValueError as error:
            if str(error) != "Unexpected Keccak lanes " + step:
                raise
            (logs / f"{name}.log").write_text(str(error), encoding="utf-8")
        else:
            raise ValueError(f"Accepted changed {name}")
        rejected.append(name)
    for name, site, change in [
        ("laneWidth", "const WIDTH: usize = 4;", "const WIDTH: usize = 2;"),
        ("laneSkip", "let mut i = 1;", "let mut i = 2;"),
        ("laneConstant", "0x8000000080008008", "0x8000000080008009"),
        ("laneRho", "rotate::<44>", "rotate::<45>"),
    ]:
        generated.write_text(translate(mutate(source, site, change)), encoding="utf-8")
        compile_module(generated, logs)
        reject(proof, "is false", logs / f"{name}.log", FORMAL, env)
        rejected.append(name)
    generated.write_text(translate(source, claims), encoding="utf-8")
    compile_module(generated, logs)
    compile_module(proof, FORMAL)
    return generated, rejected

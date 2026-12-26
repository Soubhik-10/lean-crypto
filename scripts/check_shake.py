"""Check the opt-in scalar SHAKE stream against Rust 1.97.1 release MIR."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, reject
from dsa_native_mir import blocks, body, check
from prepare_batching import prepare_modules


def digest(text):
    return hashlib.sha256(text.encode()).hexdigest()


def check_transfers(update, read):
    """Check the split, unaligned prefix/tail and complete word slices beyond the CFG pins."""
    cursor = "((*_1).1: usize)"
    for code, length, off, pair, mut in ((update, 44, 11, 10, ""), (read, 46, 15, 14, "mut ")):
        # Empty slices exit before computing a cursor or doing a permutation.
        data = "&(*_2)" if mut else "copy _2"
        entry = (
            f"bb0: {{\ngoto -> bb1;\n}}\nbb1: {{\n_3 = {data};\n"
            f"_{length} = PtrMetadata(copy _3);\nswitchInt(copy _{length}) -> [0: bb2, otherwise: bb3];"
            "\n}\nbb2: {\nreturn;\n}\nbb3: {"
        )
        # Exactly one reset and two increments for each cursor. Forbid
        # extra writes between the guard and the indexed access.
        fragments = (
            f"{cursor} = const 0_usize;",
            f"_{pair-1} = copy (_{pair}.0: &{mut}[u8]);\n_2 = copy (_{pair}.1: &{mut}[u8]);"
            f"\n_{off} = const 0_usize;",
            *(f"{cursor} = Add(copy {cursor}, const {n}_usize);\n"
              f"_{off} = Add(copy _{off}, const {n}_usize);" for n in (1, 8)),
        )
        if (not code.startswith(entry) or code.count(f"{cursor} = ") != 3 or
                code.count(f"_{off} = ") != 3 or any(code.count(f) != 1 for f in fragments)):
            raise ValueError("unexpected SHAKE cursor or empty exit")
    # Both methods split at min(len, RATE-pos), take the word path only
    # on an aligned cursor with eight bytes left, and reset after permute.
    for code, arg, rem, pos, available in ((update, 5, 45, 16, 18), (read, 9, 47, 20, 22)):
        fragments = (
            f"_{arg+3} = copy ((*_1).1: usize);\n_{arg+2} = Sub(const RATE, move _{arg+3});",
            f"::min(move _{arg}, move _{arg+2})",
            f"_{pos} = copy ((*_1).1: usize);\n_{rem} = Rem(copy _{pos}, const 8_usize);"
            f"\n_{pos-1} = Eq(move _{rem}, const 0_usize);",
            f"Ge(move _{available}, const 8_usize);",
        )
        if any(code.count(f) != 1 for f in fragments):
            raise ValueError("unexpected SHAKE block or alignment guard")
    # The word and byte paths both address state[pos / 8]. An update
    # reads and writes the same lane. A read loads it once.
    for code, word, byte, copies in ((update, 26, 37, 2), (read, 33, 38, 1)):
        for lane in (word, byte):
            index = (f"_{lane+1} = copy {cursor};\n"
                     f"_{lane} = Div(move _{lane+1}, const 8_usize);")
            if (index not in code or code.count(f"_{lane} = ") != 1 or
                    code.count(f"_{lane+1} = ") != 1):
                raise ValueError("unexpected SHAKE lane index")
        accesses = re.findall(r"\(\(\*_1\)\.0: \[u64; 25\]\)\[([^]]+)\]", code)
        if accesses != [f"_{word}"] * copies + [f"_{byte}"] * copies:
            raise ValueError("unexpected SHAKE state access")
    for code, first, offset, ptr, length, byte in ((update, 23, 11, 52, 14, 32), (read, 26, 15, 54, 18, 44)):
        if code.count(f"_{byte} = ") != 1 or f"_{byte} = copy _{offset};" not in code:
            raise ValueError("unexpected SHAKE byte offset")
        if (any(code.count(f"_{i} = ") != 1 for i in (first, first+1, first+2, ptr, ptr+1)) or
                f"_{first} = copy _{offset};\n_{first+2} = copy _{offset};\n"
                f"_{first+1} = Add(move _{first+2}, const 8_usize);" not in code or
                f"_{ptr+1} = Offset(copy _{ptr}, copy _{first});" not in code or
                f"Le(copy _{first+1}, copy _{length});" not in code):
            raise ValueError("unexpected aligned SHAKE slice")


def check_permutation(source):
    # The inverse of the scatter index is checked by lane_order. All
    # column parities are computed before the first in-place write.
    loops = """
        for rc in ROUND_CONSTANTS {
            for x in 0..5 {
                columns[x] = state[x] ^ state[x + 5] ^ state[x + 10] ^ state[x + 15] ^ state[x + 20];
            }
            for y in 0..5 {
                for x in 0..5 {
                    state[x + 5 * y] ^= columns[(x + 4) % 5] ^ columns[(x + 1) % 5].rotate_left(1);
                    work[y + 5 * ((2 * x + 3 * y) % 5)] =
                        state[x + 5 * y].rotate_left(ROTATIONS[x + 5 * y]);
                }
            }
            for y in 0..5 {
                for x in 0..5 {
                    state[x + 5 * y] =
                        work[x + 5 * y] ^ (!work[(x + 1) % 5 + 5 * y] & work[(x + 2) % 5 + 5 * y]);
                }
            }
            state[0] ^= rc;
        }
    """
    if " ".join(source.split()).count(" ".join(loops.split())) != 1:
        raise ValueError("unexpected scalar SHAKE permutation")


def bindings(mir, consumers=""):
    """Recognize just the reviewed basic blocks. Lean checks both transfer sizes."""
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
    check_transfers(loops["update"][0], loops["read"][0])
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

{consumers}
end SharedShake.Rust
"""


def consumer_bindings(matrix, ml, slh, v160):
    """Read scalar calls, accepting only the reviewed 1.97.1 control flow."""
    def method(mir, signature, expected, *, site=None, order=None):
        owner = ""
        if site:
            namespace, path = site
            owner = re.escape(namespace) + r"::<impl at [^>\n]+>::"
        head, = re.findall(r"^fn " + owner + re.escape(signature) + r"(?= \{$)", mir, re.M)
        if site and f"<impl at {path}:" not in head.replace("\\", "/"):
            raise ValueError(f"Unexpected consumer method site: {head}")
        code = blocks(body(mir, re.escape(head) + r"(?= \{)"))
        # Leave the matrix arguments to Lean. Check the whole CFG including
        # refill back edges, cleanup, and any other uses of the same reader.
        shape = re.sub(r"_12 = \[copy _[23], copy _[23]\];", order, code) if order else code
        if digest(shape) != expected:
            raise ValueError(f"Review SHAKE consumer {signature}:\n{code}")
        return code

    def mode(code):
        rate, = set(re.findall(r"Shake(?:Reader)?(?:::)?<(\d+)>", code))
        return {"168": ".shake128", "136": ".shake256"}[rate]

    poly = ("polynomial", "crates/ml-dsa/src/native/polynomial.rs")
    uniform = method(matrix, "uniform(_1: &[u8; 32], _2: u8, _3: u8) -> polynomial::Poly",
                     "2bd176c71e5ff93b13eb5d292e92578f7460b185889de79f7e2b2d330a2b1bd1",
                     site=poly, order="_12 = [copy _3, copy _2];")
    (a, b), = re.findall(r"_12 = \[copy _([23]), copy _([23])\];", uniform)
    indices = {"2": "row", "3": "col"}
    block128, = re.findall(r"_16 = \[const 0_u8; (\d+)\];", uniform)
    # On the checked little-endian target, u16::to_le_bytes lowers to a
    # transmute. The seed update precedes the two-byte nonce update.
    seeded = method(ml, "seeded_xof(_1: &[u8; 64], _2: u16) -> lean_shake::ShakeReader<136>",
                    "29e66aa82886153cfe18c199149eb3bd8163e552eff6d1fd00a53477391a6f00")
    eta = method(ml, "sample_eta(_1: &[u8; 64], _2: u16, _3: i32) -> Poly",
                 "6258ef1b80f0765c2e8007ad952757f36c9322e56569a73619c282882fa4c1f2", site=poly)
    block256, = re.findall(r"_7 = \[const 0_u8; (\d+)\];", eta)

    # start and finish are inlined here. Each body copies self.0, chains
    # the 32-byte address, chains the supplied slices, then emits N bytes.
    hashes = ("algorithm::hash", "crates/slh-dsa/src/algorithm/hash.rs")
    new = method(slh, "new(_1: &[u8]) -> Hashes<N>",
                 "af2b97069cb3f7916bbdac7d3591d17de825838ab4236022e51d0b754c72ff42", site=hashes)
    node = method(slh, "node(_1: &Hashes<N>, _2: Address, _3: &[u8]) -> [u8; N]",
                  "3995a3dd8c15eabbf9dd8d8fe376351d80f99025dec241290f35fff289f2aff8", site=hashes)
    parent = method(slh, "parent(_1: &Hashes<N>, _2: Address, _3: &[u8], _4: &[u8]) -> [u8; N]",
                    "a399158e1fcf84bb255013f12676569c4f4111edb5b37cc59a2aaf0e94a5768a", site=hashes)
    # Follow the chain receiver, not the textual ordering of basic blocks.
    def argument(code, receiver, args):
        index, = re.findall(r"::chain::<&\[u8\]>\(move _" + receiver + r", move _(\d+)\)", code)
        return args[int(index) - 3]

    children = [argument(parent, i, ["left", "right"]) for i in ("7", "6")]

    # The root re-exports the v160 implementation. Require both inlined
    # reads on the same reader at its original module path.
    context = ("v160::hash", "crates/sphincs/src/v160/../hash.rs")
    method(v160, "new(_1: &FixedBytes<40>) -> v160::hash::HashContext",
           "466389e9edb5208889ea048bbaf78fc467eed14b8917fe291a0a84572ad05d3f", site=context)
    domain = method(v160, "set_domain(_1: &mut v160::hash::HashContext, _2: u32, _3: u32) -> ()",
                    "ffcfdee27d3780d6da9a6f7ad09aef05d89f0b2f1d2e9ae3a1ac16521f7f15b2", site=context)
    reader = method(v160, "secrets(_1: &v160::hash::HashContext, _2: &FixedBytes<32>) -> SecretReader",
                    "b6b31882a03b896b80cdd308e84589eba8b260b8dd3d563f149d9f56fb1a874b", site=context)
    key = method(v160, "expand_key(_1: &FixedBytes<32>) -> (FixedBytes<20>, FixedBytes<32>)",
                 "c21857d9448bbae96cf779a34c811453b4f84c3f612df3d355460bd435a02111")
    tag, = re.findall(r'^const SEED_TAG: &\[u8; 11\] = const b"([a-zA-Z]{11})";$', v160, re.M)
    height, = re.findall(r"\(\*_6\) = const (\d+)_u8;", key)
    end, = re.findall(r"\(\*_23\)\[(\d+) of 20\]", key)
    kind, = re.findall(r"::set_domain\(move _10, const (\d+)_u32, const 0_u32\)", key)
    offset, = re.findall(r"\[(\d+) of 30\] = copy _2 as u8", domain)
    size, = re.findall(r"from \(copy _18, const (\d+)_usize\)", reader)
    pk, prf = re.findall(r"_\d+ = \[const 0_u8; (\d+)\];", key)
    return f"""
def matrixMode : Mode := {mode(uniform)}
def matrixSuffix (row col : UInt8) : Bytes := [{indices[a]}, {indices[b]}]
def matrixBlock : Nat := {block128}
def etaMode : Mode := {mode(seeded + eta)}
def etaSuffix (nonce : UInt16) : Bytes := [nonce.toUInt8, (nonce >>> 8).toUInt8]
def etaBlock : Nat := {block256}

def slhMode : Mode := {mode(new + node + parent)}
def nodeInputs (address value : Bytes) := [address, {argument(node, "5", ["value"])}]
def parentInputs (address left right : Bytes) := [address, {", ".join(children)}]

def secretMode : Mode := {mode(reader + key)}
def secretPrefix : Bytes :=
  let zeros : Bytes := List.replicate 82 0
  let pk := (({list(tag.encode())} ++ zeros).take {end}) ++ [{height}]
  let addr := ((pk ++ zeros).take {offset}) ++ [{kind}]
  (addr ++ zeros).take {size}
def secretWidths : Nat × Nat := ({pk}, {prf})
"""


def snapshot():
    files = [ROOT / "Cargo.toml", ROOT / "Cargo.lock", ROOT / "crates/shake/Cargo.toml",
             *sorted((ROOT / "crates/shake/src").rglob("*.rs")),
             FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "ethlib.json",
             FORMAL / "Batching/Keccak.lean", *sorted((FORMAL / "SharedShake").glob("*.lean")),
             *(FORMAL / f"LeanCrypto/{name}.lean" for name in ("Audit", "Bytes", "Hash", "Shake")),
             Path(__file__).resolve(), ROOT / "scripts/check_lean_library.py",
             ROOT / "scripts/dsa_native_mir.py", ROOT / "scripts/prepare_batching.py"]
    for crate in ("ml-dsa", "slh-dsa", "sphincs"):
        root = ROOT / "crates" / crate
        manifest = root / "Cargo.toml"
        config = tomllib.loads(manifest.read_text(encoding="utf-8"))
        dep = config["dependencies"]["lean-shake"]
        if (dep.get("path") != "../shake" or dep.get("package", "lean-shake") != "lean-shake"
                or config["features"]["shared-shake"] != ["dep:lean-shake"]):
            raise ValueError(f"Review shared-shake dependency in {manifest}")
        files.extend([manifest, *sorted((root / "src").rglob("*.rs"))])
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
    rustc = subprocess.check_output(["rustc", "+1.97.1", "-vV"], cwd=ROOT, text=True)
    target, = re.findall(r"^host: (\S+)$", rustc, re.M)
    if not target.startswith("x86_64-"):
        raise ValueError("The reviewed scalar consumer MIR requires an x86-64 host")

    def emit(crate, features=(), *, scalar=False):
        dest = logs / ("matrix.mir" if scalar else f"{crate}.mir")
        args = ["--features", ",".join(features)] if features else []
        # SSE2 builds omit Poly::uniform outside cfg(test). Do not infer a
        # production dispatch to this scalar path from its availability here.
        flags = ["--cfg", "test"] if scalar else []
        subprocess.run(["cargo", "+1.97.1", "rustc", "--release", "--locked", "--lib",
                        "-p", "lean-" + crate, "--target", target, *args,
                        "--", *flags, f"--emit=mir={dest}"], cwd=ROOT, check=True)
        return dest.read_text(encoding="utf-8")

    check_permutation((ROOT / "crates/shake/src/scalar.rs").read_text(encoding="utf-8"))
    source = emit("shake")
    shared = ["shared-shake"]
    matrix = emit("ml-dsa", shared, scalar=True)
    ml = emit("ml-dsa", shared)
    slh = emit("slh-dsa", shared)
    v160 = emit("sphincs", [*shared, "v160"])
    consumers = consumer_bindings(matrix, ml, slh, v160)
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
        ("Rotation", "const 62_u32", "const 61_u32"),
        ("Rate", rate, rate.replace("168", "136")),
        ("Suffix", "_2 = Shl(const 31_u64", "_2 = Shl(const 1_u64"),
    ]:
        generated.write_text(bindings(mutate(source, site, replacement), consumers), encoding="utf-8")
        compile_module(generated, logs)
        reject(proof, "is false", logs / f"negative{name}.log", FORMAL, env)
    controls = [
        ("lane order", "Review permute basic blocks", "_56 = Mul(const 2_usize", "_56 = Mul(const 3_usize"),
        ("reader offset", "unexpected SHAKE cursor", "_15 = Add(copy _15, const 1_usize)", "_15 = Add(copy _15, const 2_usize)"),
        ("aligned input", "unexpected aligned SHAKE slice", "_53 = Offset(copy _52, copy _23);",
         "_53 = Offset(copy _52, copy _24);"),
        ("aligned output", "unexpected aligned SHAKE slice", "_55 = Offset(copy _54, copy _26);",
         "_55 = Offset(copy _54, copy _27);"),
        ("shifted lane", "unexpected SHAKE lane index", "_33 = Div(move _34, const 8_usize);",
         "_33 = Div(move _34, const 8_usize);\n_33 = Add(copy _33, const 1_usize);"),
        ("early advance", "unexpected SHAKE cursor", "_46 = PtrMetadata(copy _3);",
         "((*_1).1: usize) = Add(const 1_usize, copy ((*_1).1: usize));\n_46 = PtrMetadata(copy _3);"),
        ("empty read", "unexpected SHAKE cursor", "switchInt(copy _46) -> [0: bb2, otherwise: bb3];",
         "switchInt(copy _46) -> [0: bb3, otherwise: bb3];"),
    ]
    for name, diagnostic, site, replacement in controls:
        changed = mutate(source, site, replacement)
        try:
            bindings(changed)
        except ValueError as error:
            if not str(error).startswith(diagnostic):
                raise
        else:
            raise ValueError(f"Accepted changed {name}")

    # Let Lean catch reordered update bytes independently of the CFG pin.
    swapped = mutate(matrix, "_12 = [copy _3, copy _2];", "_12 = [copy _2, copy _3];")
    generated.write_text(bindings(source, consumer_bindings(swapped, ml, slh, v160)), encoding="utf-8")
    compile_module(generated, logs)
    reject(proof, "Rust.matrixSuffix row col = [col, row]", logs / "negativeMatrixOrder.log", FORMAL, env)

    generated.write_text(bindings(source, consumers), encoding="utf-8")
    compile_module(generated, logs)
    compile_module(proof, FORMAL)
    compile_module(FORMAL / "SharedShake/Optimized.lean", FORMAL)
    subprocess.run([*command, "--run", audit], cwd=FORMAL, env=env, check=True)
    audit_controls(audit.read_text(encoding="utf-8"), "SharedShake", logs, FORMAL, env)
    if before != snapshot():
        raise RuntimeError("SHAKE inputs changed during checking")
    evidence = {"lean": lean, "rustc": rustc, "sources": before, "mir": digest(source),
                "bindings": digest(generated.read_text(encoding="utf-8")),
                "consumers": {name: digest(mir) for name, mir in [
                    ("matrix", matrix), ("ml-dsa", ml), ("slh-dsa", slh), ("sphincs", v160)]},
                "scope": "x86-64 shared-shake scalar calls, cfg(test) matrix, optimized loops and scalar Keccak-f",
                "rejected": ["rate", "suffix", "rotation", "matrix input order", "missing contract",
                             "injected assumption", *[c[0] for c in controls]]}
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs / "evidence.json")


if __name__ == "__main__":
    main()

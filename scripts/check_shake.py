"""Check the opt-in scalar SHAKE stream against Rust 1.97.1 release MIR."""

import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import time
import tomllib

from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject
from dsa_native_mir import blocks, body, check
from keccak_lanes import LANES, check_lanes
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


def bindings(mir, consumers="", claims=None):
    """Recognize just the reviewed basic blocks. Lean checks both transfer sizes."""
    def method(signature, lemma=None):
        # Select a unique definition, even when a trait and an inherent method
        # would otherwise have the same printed MIR signature.
        suffix = re.escape(signature) + r"(?= \{)"
        site, = re.findall(r"^fn <impl at ([^>\n]+)>::" + suffix, mir, re.M)
        if not site.replace("\\", "/").startswith("crates/shake/src/lib.rs:"):
            raise ValueError(f"Unexpected SHAKE implementation site: {site}")
        if claims is not None and lemma:
            claims.add(("shake/src/lib.rs", signature.split("(", 1)[0], "SharedShake." + lemma))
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

    check(method("default() -> Shake<RATE>", "stream"), """
_1 = [const 0_u64; 25];
_0 = Shake::<RATE> { state: move _1, pos: const 0_usize };
""")
    for ty in ("Shake", "ShakeReader"):
        check(method(f"clone(_1: &{ty}<RATE>) -> {ty}<RATE>"), "_0 = copy (*_1);")

    final = blocks(method("finalize_xof(_1: Shake<RATE>) -> ShakeReader<RATE>", "finalize_eq"))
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
        if claims is not None:
            lemma = {"update": "absorbFast_eq", "read": "readFast_eq", "permute": "permutation"}[name]
            path = "shake/src/scalar.rs" if name == "permute" else "shake/src/lib.rs"
            claims.add((path, name, "SharedShake.Optimized." + lemma))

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


def consumer_methods(claims):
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
        if claims is not None and site:
            method_name = signature.split("(", 1)[0]
            if namespace == "polynomial":
                lemma = "ml_refills"
            elif namespace == "algorithm::hash":
                lemma = "slh_parent" if method_name == "parent" else "slh_node"
                if method_name == "new":
                    # Resolve Hashes::new relative to Address::new by its MIR site.
                    line = int(head.replace("\\", "/").split(f"<impl at {path}:", 1)[1].split(":", 1)[0])
                    before = (ROOT / path).read_text(encoding="utf-8").splitlines()[:line - 1]
                    position = 1 + len(re.findall(r"\bfn new\b", "\n".join(before)))
                    if position > 1:
                        method_name += f"#{position}"
            elif namespace == "v160::hash":
                lemma = "v160_prefix" if method_name in ("new", "set_domain") else "v160_secrets"
            else:
                raise ValueError(f"Unknown consumer namespace: {namespace}")
            file = os.path.normpath(path).replace("\\", "/").removeprefix("crates/")
            claims.add((file, method_name, "SharedShake." + lemma))
        return code

    def mode(code):
        rate, = set(re.findall(r"Shake(?:Reader)?(?:::)?<(\d+)>", code))
        return {"168": ".shake128", "136": ".shake256"}[rate]

    return method, mode


def dsa_bindings(matrix, ml, slh, inputs, claims=None):
    method, mode = consumer_methods(claims)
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
    return f"""module
public import SharedShake.Rust
@[expose] public section
namespace SharedShake.Rust
open LeanCrypto LeanCrypto.Shake

def matrixMode : Mode := {mode(uniform)}
def matrixSuffix (row col : UInt8) : Bytes := [{indices[a]}, {indices[b]}]
def matrixBlock : Nat := {block128}
def etaMode : Mode := {mode(seeded + eta)}
def etaSuffix (nonce : UInt16) : Bytes := [nonce.toUInt8, (nonce >>> 8).toUInt8]
def etaBlock : Nat := {block256}

def slhMode : Mode := {mode(new + node + parent)}
def nodeInputs (address value : Bytes) := [address, {argument(node, "5", ["value"])}]
def parentInputs (address left right : Bytes) := [address, {", ".join(children)}]
{dsa_calls(inputs, claims)}
end SharedShake.Rust
"""


def reader_bindings(v160, inputs, claims=None):
    method, mode = consumer_methods(claims)
    # The root re-exports the v160 implementation. Require both inlined
    # reads on the same reader at its original module path.
    context = ("v160::hash", "crates/sphincs/src/v160/../hash.rs")
    method(v160, "take(_1: &mut SecretReader) -> [u8; N]",
           "ea20855298b150c40c4ef0d606bbf53eccb2110ce27e8714b328bc05e4a7b603", site=context)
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
def secretMode : Mode := {mode(reader + key)}
def secretPrefix : Bytes :=
  let zeros : Bytes := List.replicate 82 0
  let pk := (({list(tag.encode())} ++ zeros).take {end}) ++ [{height}]
  let addr := ((pk ++ zeros).take {offset}) ++ [{kind}]
  (addr ++ zeros).take {size}
def secretWidths : Nat × Nat := ({pk}, {prf})
{reader_calls(inputs, claims)}
"""


READER_FILES = {
    "address": "sphincs/src/hash.rs", "vparams": "sphincs/src/v160/params.rs",
    "chains": "sphincs/src/wots/core.rs", "fors": "sphincs/src/fors.rs", "tree": "sphincs/src/tree.rs",
}
DSA_FILES = {
    "ml": "ml-dsa/src/native/algorithm.rs", "poly": "ml-dsa/src/native/polynomial.rs",
    "params": "ml-dsa/src/native/mod.rs", "slh": "slh-dsa/src/algorithm.rs",
    "hash": "slh-dsa/src/algorithm/hash.rs", "wots": "slh-dsa/src/algorithm/wots.rs",
}


def call_sources(files):
    return {k: " ".join(re.sub(r"//[^\n]*", "", (ROOT / "crates" / path).read_text(encoding="utf-8")).split())
            for k, path in files.items()}


def scalar_calls(src, files, claims):
    """Lower the reviewed scalar calls, including updates in generic Rust bodies."""
    def require(file, fragment, count=1, *, lemma=None):
        if src[file].count(" ".join(fragment.split())) != count:
            raise ValueError(f"Unexpected SHAKE calls in {file}: {fragment.strip()}")
        if claims is not None and lemma:
            method, = re.findall(r"\bfn (\w+)", fragment)
            claims.add((files[file], method, "SharedShake.Consumers." + lemma))

    def capture(file, pattern):
        result, = re.findall(pattern, src[file])
        return result

    return require, capture


def dsa_calls(src, claims):
    require, capture = scalar_calls(src, DSA_FILES, claims)
    require("ml", """fn xof(output: &mut [u8], inputs: &[&[u8]]) {
        let mut state = Shake256::default();
        for part in inputs { state.update(part); } state.finalize_xof().read(output);""", lemma="ml_seed")
    require("ml", """let mut expanded = Zeroizing::new([0u8; 128]);
        xof(&mut expanded[..], &[seed, &[K as u8, L as u8]]);
        let (rho, rest) = expanded.split_at(32); let (rho_prime, k) = rest.split_at(64);""")
    require("ml", "let mut tr = [0; 64]; xof(&mut tr, &[encoded]);")
    require("ml", "xof(tr, &[&public.encoded]);")
    require("ml", "let Ok(len) = u8::try_from(context.len()) else { return false; };")
    require("ml", "let mu = message_hash(&self.tr, message, context, len);")
    require("ml", """let len = u8::try_from(context.len()).map_err(|_| Error::new())?;
        let mu = message_hash(&public.tr, message, context, len);
        let mut mask_seed = Zeroizing::new([0; 64]);""")
    # Bind the order of the variable-length fields and the hedging inputs
    # in Lean so that a permutation with the same slice types still fails.
    domain, first, second = capture("ml", r"let mut mu = \[0; 64\]; xof\(&mut mu, "
        r"&\[tr, &\[(\d+), len\], (context|message), (context|message)\]\); mu")
    mask = capture("ml", r"xof\(&mut mask_seed\[\.\.\], &\[(.*?)\]\);")
    args = {"&self.secret.k": "key", "random": "random", "&mu": "mu"}
    mask_parts = ", ".join(args[x] for x in mask.split(", "))
    require("ml", "for nonce in (0..=usize::from(u16::MAX) + 1 - L).step_by(L) {")
    require("ml", "Poly::sample_mask(&mask_seed, (nonce + i) as u16, params.gamma1)")
    require("poly", """fn sample_mask(seed: &[u8; 64], nonce: u16, gamma1: i32) -> Self {
        let bits = gamma1.ilog2() + 1; let mask = (1u32 << bits) - 1;
        let mut packed = Zeroizing::new([0; 640]); let bytes = &mut packed[..32 * bits as usize];
        seeded_xof(seed, nonce).read(bytes);""", lemma="ml_mask")
    require("ml", "let mut digest = Shake256::default(); digest.update(&mu);", 2)
    require("ml", "let packed = &mut packed[..N * w1_bits / 8];", 2)
    require("ml", "for (i, row) in self.matrix.iter().enumerate() {")
    require("ml", """pack(packed, w1_bits, |j| u32::from(high[j])); digest.update(packed);
        start = end; } let mut expected = [0; 48]; let expected = &mut expected[..params.challenge_len];
        digest.finalize_xof().read(expected);""")
    require("ml", """for poly in w.iter() {
        pack(packed, w1_bits, |i| decompose::<GAMMA2>(poly.0[i]).0 as u32); digest.update(packed); }
        let mut trial_challenge = Zeroizing::new([0; 48]);
        let trial_challenge = &mut trial_challenge[..params.challenge_len];
        digest.finalize_xof().read(trial_challenge);""")
    require("ml", "((Q - 1) / (2 * GAMMA2) - 1).ilog2() as usize + 1")
    require("ml", "let mut c_ntt = Poly::challenge(challenge_bytes, params.tau);")
    require("ml", "let mut c_ntt = Zeroizing::new(Poly::challenge(trial_challenge, params.tau));")
    require("poly", """fn challenge(seed: &[u8], tau: usize) -> Self {
        let mut xof = Shake256::default(); xof.update(seed);
        let mut reader = xof.finalize_xof(); let mut signs = [0; 8];
        reader.read(&mut signs); let mut signs = u64::from_le_bytes(signs);
        let mut poly = Self::ZERO; let mut byte = [0]; for i in (N - tau)..N {
        reader.read(&mut byte); while usize::from(byte[0]) > i { reader.read(&mut byte); }""", lemma="ml_challenge")
    profiles = []
    for variant in ("44", "65"):
        k, l, gamma = capture("params", rf"native_params!\(MlDsa{variant}, U\d+, U\d+, "
                            rf"(\d+), (\d+), \d+, ([\d_]+), algorithm::ML{variant}\);")
        power, size = capture("ml", rf"const ML{variant}: Params = Params \{{ [^}}]*?"
                              r"gamma1: 1 << (\d+), omega: \d+, challenge_len: (\d+),")
        profiles.append(f"({k}, {l}, {power}, {int(gamma)}, {size})")

    require("hash", """fn message(first: &[u8], second: &[u8], msg: &[u8], ctx: &[u8], out: &mut [u8]) {
        let mut hash = Shake256::default(); hash.update(first); hash.update(second);
        hash.update(&[0, ctx.len() as u8]); hash.update(ctx); hash.update(msg); hash.finalize_xof_into(out);""",
            lemma="slh_message")
    require("slh", "hash::message(prf, random, msg, ctx, r); let mut path = self.indices(r, pk, msg, ctx);")
    require("slh", """let size = md_bytes + tree_bytes + self.xmss_height.div_ceil(8);
        let mut digest = [0; 49]; hash::message(r, pk, msg, ctx, &mut digest[..size]);""")
    require("hash", "self.0.clone().chain(addr.0)")
    require("hash", "let mut out = [0; N]; hash.finalize_xof_into(&mut out); out")
    require("hash", """self.0[16..20].copy_from_slice(&kind.to_be_bytes());
        self.0[20..24].copy_from_slice(&(key_pair as u32).to_be_bytes()); self.0[24..].fill(0);""")
    require("wots", "let mut ends = self.start(addr.domain(WOTS_PK, key));", 2)
    require("wots", "for start in (0..tail).step_by(WIDTH) {")
    require("wots", "for i in tail..chains {")
    require("wots", "for (window, mut nodes) in windows.iter().copied().enumerate() {")
    require("wots", "for (i, mut value) in chains.iter().copied().enumerate().skip(tail) {")
    require("wots", "for value in values.iter() { ends.update(value); }")
    require("wots", "ends.update(nodes.as_flattened());")
    require("wots", "finish(ends)", 3)
    require("wots", "ends.update(&value);", 2)
    require("slh", "let mut roots = hashes.start(addr.domain(FORS_ROOTS, path.leaf));", 2)
    require("slh", "for (&target, part) in path .fors .iter() .zip(fors.chunks_exact_mut((1 + self.fors_height) * N)) {")
    require("slh", "for (group, parts) in groups.iter().zip(&mut paths) {")
    require("slh", "for (&target, part) in indices.iter().zip(fors.chunks_exact(stride)) {")
    require("slh", "roots.update(&leaves.build(self.fors_height, target, selected, auth));")
    require("slh", "roots.update(&root);")
    require("slh", "let batch = hashes.fors_roots(tree, group, parts, self.fors_height); roots.update(batch.as_flattened());")
    require("slh", "roots.update(&hashes.climb(tree, target, leaf, auth));")
    require("slh", "finish(roots)", 2)
    sizes = []
    for name in ("128S", "256S", "256F"):
        n, layers, height, trees, bits = capture("slh", rf"const SHAKE{name}: Params<(\d+)> = Params \{{ "
            r"layers: (\d+), xmss_height: (\d+), fors_trees: (\d+), fors_height: (\d+),")
        sizes.append(f"({n}, {layers}, {height}, {trees}, {bits})")
    wots_pk = capture("wots", r"const WOTS_PK: u32 = (\d+);")
    fors_pk = capture("slh", r"const FORS_ROOTS: u32 = (\d+);")
    return f"""
def mlProfile (large : Bool) : Nat × Nat × Nat × Nat × Nat :=
  if large then {profiles[1]} else {profiles[0]}
def muArgs (tr context message : Bytes) :=
  [tr, [{domain}, context.length.toUInt8], {first}, {second}]
def maskArgs (key random mu : Bytes) := [{mask_parts}]
def slhProfiles : List (Nat × Nat × Nat × Nat × Nat) := [{", ".join(sizes)}]
def slhDomains : UInt32 × UInt32 := ({wots_pk}, {fors_pk})
"""


def reader_calls(src, claims=None):
    require, capture = scalar_calls(src, READER_FILES, claims)
    require("address", """self.0[NODE_BYTES + 9] = domain as u8;
        self.0[NODE_BYTES + 10..NODE_BYTES + 14].copy_from_slice(&key_pair.to_be_bytes());
        self.0[NODE_BYTES + 14..PREFIX_BYTES].fill(0);""")
    require("address", """self.0[NODE_BYTES + 14..NODE_BYTES + 18].copy_from_slice(&height_or_chain.to_be_bytes());
        self.0[NODE_BYTES + 18..PREFIX_BYTES].copy_from_slice(&index_or_step.to_be_bytes());""")
    require("address", """let mut hasher = Shake256::default(); hasher.update(&self.0[..PREFIX_BYTES]);
        hasher.update(seed.as_slice()); SecretReader(hasher.finalize_xof())""")
    require("address", "let mut bytes = [0; N]; self.0.read(&mut bytes); bytes")
    require("chains", """fn chain_secrets(address: &mut HashContext, seed: &B256, key_pair: u32) -> SecretReader {
        address.set_domain(WOTS_PRF, key_pair); address.set_position(0, 0);
        let secrets = address.secrets(seed); address.set_domain(WOTS_CHAIN, key_pair); secrets""", lemma="wots_take")
    require("chains", "address.secrets(seed)", 1)
    require("chains", "let mut secrets = chain_secrets(address, seed, key_pair);", 2)
    require("chains", "while lane < WIDTH { values[lane] = Node::new(secrets.take()); lane += 1; }")
    require("chains", "while chain < WOTS_CHAINS { let node = Node::new(secrets.take());", 2)
    require("fors", """address.set_domain(FORS_PRF, key_pair); let mut readers = bases.map(|base| {
        address.set_position(0, base); address.secrets(seed) });""")
    require("fors", "let bases = core::array::from_fn(|lane| ((first + lane) as u32) << FORS_HEIGHT);")
    require("fors", """for leaf in 0..1 << FORS_HEIGHT {
        let mut positions = bases.map(|base| base + leaf);
        let values = core::array::from_fn(|lane| { let secret = Node::new(readers[lane].take());""")
    require("fors", """address.set_domain(6, key_pair); address.set_position(0, (tree_index as u32) << FORS_HEIGHT);
        let secrets = address.secrets(seed);""")
    require("tree", "let secret = Node::new(secrets.take()); address.set_domain(FORS_TREE, *key_pair);")
    require("fors", "address.secrets(seed)", 2)
    wots_prf = capture("chains", r"const WOTS_PRF: u32 = (\d+);")
    fors_prf = capture("fors", r"const FORS_PRF: u32 = (\d+);")
    height = capture("vparams", r"const FORS_HEIGHT: u32 = (\d+);")
    width = capture("vparams", r"const NODE_BYTES: usize = (\d+);")
    return f"""
def secretDomains : UInt8 × UInt8 := ({wots_prf}, {fors_prf})
def secretShape : Nat × Nat := ({height}, {width})
"""


def snapshot(*, dsa):
    kernel = ROOT / "crates/keccak-lanes/Cargo.toml"
    config = tomllib.loads(kernel.read_text(encoding="utf-8"))
    workspace = tomllib.loads((ROOT / "Cargo.toml").read_text(encoding="utf-8"))["workspace"]
    target = 'cfg(all(target_arch = "x86_64", target_feature = "sse2"))'
    if (workspace["dependencies"]["lean-keccak-lanes"].get("path") != "crates/keccak-lanes"
            or config["package"]["name"] != "lean-keccak-lanes"
            or config.get("lib", {}).get("path", "src/lib.rs") != "src/lib.rs"):
        raise ValueError("Review the shared Keccak lane source")
    proofs = FORMAL / "SharedShake"
    modules = sorted(proofs.glob("*.lean")) if dsa else [proofs / "Contracts.lean", proofs / "Optimized.lean"]
    files = [ROOT / "Cargo.toml", ROOT / "Cargo.lock", ROOT / "crates/shake/Cargo.toml",
             *sorted((ROOT / "crates/shake/src").rglob("*.rs")),
             FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "ethlib.json",
             FORMAL / "Batching/Keccak.lean", FORMAL / "Batching/Constants.lean",
             kernel, ROOT / "crates" / LANES, ROOT / "scripts/keccak_lanes.py",
             *modules,
             *(FORMAL / f"LeanCrypto/{name}.lean" for name in ("Audit", "Bytes", "Hash", "Shake")),
             Path(__file__).resolve(), ROOT / "scripts/check_lean_library.py",
             ROOT / "scripts/dsa_native_mir.py", ROOT / "scripts/prepare_batching.py"]
    for crate in (("ml-dsa", "slh-dsa", "sphincs") if dsa else ("sphincs",)):
        root = ROOT / "crates" / crate
        manifest = root / "Cargo.toml"
        config = tomllib.loads(manifest.read_text(encoding="utf-8"))
        dep = config["dependencies"]["lean-shake"]
        if (dep.get("path") != "../shake" or dep.get("package", "lean-shake") != "lean-shake"
                or config["features"]["shared-shake"] != ["dep:lean-shake"]):
            raise ValueError(f"Review shared-shake dependency in {manifest}")
        if crate in ("ml-dsa", "slh-dsa"):
            if config["target"][target]["dependencies"]["lean-keccak-lanes"] != {"workspace": True}:
                raise ValueError(f"Review Keccak lane dependency in {manifest}")
        files.extend([manifest, *sorted((root / "src").rglob("*.rs"))])
    hashes = {}
    for path in files:
        if path.suffix == ".lean":
            check_proof(path, path.read_bytes())
        hashes[path.relative_to(ROOT).as_posix()] = digest(path.read_text(encoding="utf-8"))
    return hashes


def emit_inputs(logs, *, dsa):
    """Both jobs generate the stream and reader. Only the library consumes DSA."""
    started = time.monotonic()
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
    consumers = {}
    if dsa:
        consumers["matrix"] = emit("ml-dsa", shared, scalar=True)
        consumers["ml-dsa"] = emit("ml-dsa", shared)
        consumers["slh-dsa"] = emit("slh-dsa", shared)
    consumers["sphincs"] = emit("sphincs", [*shared, "v160"])
    print(f"SHAKE MIR: {1 + len(consumers)} cargo rustc calls in {time.monotonic() - started:.2f}s")
    return rustc, source, consumers


def main():
    before = snapshot(dsa=True)
    lean = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip()
    pin = json.loads((FORMAL / "ethlib.json").read_text(encoding="utf-8"))
    if (pin["repository"] != "ethereum/EthLib" or
            pin["toolchain"] != (FORMAL / "lean-toolchain").read_text().strip() or
            not lean.startswith("Lean (version " + pin["toolchain"].split(":v")[1] + ",")):
        raise ValueError("Unexpected Lean or EthLib version")
    prepare_modules(pin["repository"], pin, offline=False)
    subprocess.run(["lake", "build", "LeanCrypto", "Batching"], cwd=FORMAL, check=True)
    check_bindings(before, lean, FORMAL / ".lake/build/lib/lean")


def check_bindings(before, lean, library):
    logs = FORMAL / ".cache/library-evidence" / f"shake-{time.time_ns()}"
    (logs / "SharedShake").mkdir(parents=True)
    rustc, source, mir = emit_inputs(logs, dsa=True)
    claims = set()
    reader = call_sources(READER_FILES)
    consumers = reader_bindings(mir["sphincs"], reader, claims)
    matrix, ml, slh = mir["matrix"], mir["ml-dsa"], mir["slh-dsa"]
    inputs = call_sources(DSA_FILES)
    dsa = dsa_bindings(matrix, ml, slh, inputs, claims)
    env = dict(os.environ, LEAN_PATH=os.pathsep.join([str(logs), str(library)]))
    generated = logs / "SharedShake/Rust.lean"
    proof = FORMAL / "SharedShake/Contracts.lean"
    dsa_generated = logs / "SharedShake/DsaRust.lean"
    dsa_proof = FORMAL / "SharedShake/Dsa.lean"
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

    generated.write_text(bindings(source, consumers, claims), encoding="utf-8")
    compile_module(generated, logs)
    compile_module(proof, FORMAL)

    # These changes bypass all hashes. Lean checks the recovered argument
    # order. A fresh reader in the loop must fail before a binding is emitted.
    swapped_msg = mutate(inputs["ml"], "&[tr, &[0, len], context, message]",
                         "&[tr, &[0, len], message, context]")
    wrong = dsa_bindings(matrix, ml, slh, inputs | {"ml": swapped_msg})
    dsa_generated.write_text(wrong, encoding="utf-8")
    compile_module(dsa_generated, logs)
    reject(dsa_proof, "msg ++ ctx", logs / "negativeMessageOrder.log", FORMAL, env)
    reset = mutate(reader["fors"], "readers[lane].take()", "address.secrets(seed).take()")
    try:
        reader_calls(reader | {"fors": reset})
    except ValueError as error:
        if not str(error).startswith("Unexpected SHAKE calls in fors:"):
            raise
        (logs / "negativeReaderReset.log").write_text(str(error), encoding="utf-8")
    else:
        raise ValueError("Accepted a reset reader")

    # Let Lean catch reordered update bytes independently of the CFG pin.
    swapped = mutate(matrix, "_12 = [copy _3, copy _2];", "_12 = [copy _2, copy _3];")
    dsa_generated.write_text(dsa_bindings(swapped, ml, slh, inputs), encoding="utf-8")
    compile_module(dsa_generated, logs)
    reject(dsa_proof, "Rust.matrixSuffix row col = [col, row]", logs / "negativeMatrixOrder.log", FORMAL, env)

    dsa_generated.write_text(dsa, encoding="utf-8")
    compile_module(dsa_generated, logs)
    compile_module(dsa_proof, FORMAL)
    lane_rust, lane_controls = check_lanes(logs, claims, compile_module, env)
    compile_module(FORMAL / "SharedShake/Optimized.lean", FORMAL)
    subprocess.run([*command, "--run", audit], cwd=FORMAL, env=env, check=True)
    audit_controls(audit.read_text(encoding="utf-8"), "SharedShake", logs, FORMAL, env)
    if before != snapshot(dsa=True):
        raise RuntimeError("SHAKE inputs changed during checking")
    record_bindings("SharedShake", claims)
    evidence = {"lean": lean, "rustc": rustc, "sources": before, "mir": digest(source),
                "bindings": digest(generated.read_text(encoding="utf-8")),
                "dsa_bindings": digest(dsa_generated.read_text(encoding="utf-8")),
                "lane_bindings": digest(lane_rust.read_text(encoding="utf-8")),
                "consumers": {name: digest(text) for name, text in mir.items()},
                "scope": "x86-64 shared-shake scalar calls, cfg(test) matrix, optimized loops and scalar, two- and four-lane Keccak-f",
                "rejected": ["rate", "suffix", "rotation", "matrix input order", "missing contract",
                             "injected assumption", *[c[0] for c in controls]]}
    evidence["rejected"].extend(["message order", "reader reset", *lane_controls])
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs / "evidence.json")


if __name__ == "__main__":
    main()

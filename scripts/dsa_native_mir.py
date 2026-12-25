"""Interpret a narrow, pinned subset of Rust 1.97.1 MIR for the native DSA proofs.

The trusted checks match the full basic blocks of the selected functions.
Other functions, the compiler, and the cryptographic dependencies remain
outside this source linkage.
"""

import hashlib
import re

ML = {"MlDsa44": "ML44", "MlDsa65": "ML65"}
SLH = {
    "SlhDsaShake128s": "SHAKE128S",
    "SlhDsaShake256s": "SHAKE256S",
    "SlhDsaShake256f": "SHAKE256F",
}


def body(mir, heading):
    """Return the first matching body. Rust prints runtime MIR before CTFE MIR."""
    match = re.search(r"^" + heading + r"[^\r\n]* \{\n(.*?)^\}", mir, re.M | re.S)
    if not match:
        raise ValueError(f"Missing native MIR body: {heading}")
    return "\n".join(line.strip() for line in match[1].splitlines()
                     if line.strip() and not line.strip().startswith(("StorageLive(", "StorageDead(")))


def blocks(mir_body):
    return mir_body[mir_body.index("bb0: {"):]


def check(mir_body, code):
    expected = "bb0: {\n" + code.strip() + "\nreturn;\n}"
    if blocks(mir_body) != expected:
        raise ValueError("Unexpected native MIR body:\n" + blocks(mir_body))


def tables(mir, actual, family):
    params = ML if family == "ml-dsa" else SLH
    present = [variant for variant, name in params.items()
               if re.search(r"^const " + name + r": (?:algorithm::)?Params\b", mir, re.M)]
    if set(present) != params.keys() or not set(actual) <= params.keys():
        raise ValueError(f"Expected native family {list(params)}, MIR contains {present}")
    result = []
    for variant in actual:
        name = params[variant]
        source = body(mir, "const " + name + ":")
        if family == "slh-dsa":
            fields = re.fullmatch(r"bb0: \{\n_0 = Params::<(\d+)> \{ "
                                  r"layers: const (\d+)_usize, xmss_height: const (\d+)_usize, "
                                  r"fors_trees: const (\d+)_usize, fors_height: const (\d+)_usize "
                                  r"\};\nreturn;\n\}", blocks(source))
            structure = "SlhParams"
        else:
            fields = re.fullmatch(
                r'bb0: \{\n_2 = const (\d+)_i32 as u32 \(IntToInt\);\n'
                r'_3 = Lt\(move _2, const 32_u32\);\n'
                r'assert\(move _3, "attempt to shift left by .*?", const \1_i32\) '
                r'-> \[success: bb1, unwind continue\];\n\}\nbb1: \{\n'
                r'_1 = Shl\(const 1_i32, const \1_i32\);\n'
                r'_0 = (?:algorithm::)?Params \{ eta: const (\d+)_i32, tau: const (\d+)_usize, '
                r'beta: const (\d+)_i32, gamma1: move _1, omega: const (\d+)_usize, '
                r'challenge_len: const (\d+)_usize \};\nreturn;\n\}', blocks(source))
            structure = "MlParams"
        if not fields or (family == "ml-dsa" and int(fields[1]) >= 31):
            raise ValueError(f"Unexpected parameter initializer: {source}")
        numbers = fields.groups()
        if family == "ml-dsa":
            # Confirm the matrix dimensions and gamma2 are used by both
            # expanded signing and verification dispatch.
            signs = set(re.findall(
                r"Secret::<(\d+), (\d+), (\d+)>::sign::<(\d+)>"
                r"\([^;\n]*const native::algorithm::" + name + r"\b", mir))
            checks = set(re.findall(
                r"Public::<(\d+), (\d+)>::verify::<(\d+)>"
                r"\([^;\n]*const native::algorithm::" + name + r"\b", mir))
            if len(signs) != 1 or len(checks) != 1:
                raise ValueError(f"Missing native sign or verify dispatch for {variant}")
            k, ell, public_bytes, gamma2 = next(iter(signs))
            if checks != {(k, ell, gamma2)}:
                raise ValueError(f"Different native sign and verify parameters for {variant}")
            numbers += (k, ell, public_bytes, gamma2)
        numbers = ", ".join(numbers)
        result.append(f"def {variant} : {structure} := ⟨{numbers}⟩")
    return "\n".join(result)


def ml_signing_flow(mir):
    """Project the normal edges and possible output uses of Secret::sign."""
    source = body(mir, r"fn (?:native::)?algorithm::<impl at [^>]+>::sign\(_1: &Secret<K, L, PK>, "
                  r"_2: Params, _3: &Public<K, L>, _4: &\[u8\], _5: &\[u8\], _6: &\[u8; 32\], _7: &mut \[u8\]\)")
    code = blocks(source)
    # Closure locations contain the absolute registry and sysroot paths.
    normalized = re.sub(r"\{closure@[^{}\n]+\}", "C", code)
    if hashlib.sha256(normalized.encode()).hexdigest() != (
            "1bd84766a39177070bb9c17dfa0ba33d394ebc879e4f06b0a3c4956797ab4577"):
        raise ValueError("review the ML-DSA signing flow before refreshing the output proof")

    nodes = {int(i): block for i, block in re.findall(r"^bb(\d+): \{\n(.*?)^\}", code, re.M | re.S)}
    # The three splits only partition the caller's slice. Track both fields of
    # each pair. Any other use (even a length read) can affect all output bytes.
    aliases = {7}
    splits = set()
    for pair, parent, left, right in [(30, 7, 28, 29), (39, 29, 37, 38), (43, 38, 41, 42)]:
        split, = re.findall(rf"^_{pair} = slice::<impl \[u8\]>::split_at_mut\("
                            rf"move _{parent}, (?:copy|move) _\d+\) -> .*", code, re.M)
        splits.add(split)
        for field, dest in enumerate((left, right)):
            line = f"_{dest} = copy (_{pair}.{field}: &mut [u8]);"
            if code.count(line) != 1:
                raise ValueError("unexpected ML-DSA output projection")
            splits.add(line)
        aliases.update((pair, left, right))
    edges, uses, errors = [], [], []
    for i, block in nodes.items():
        # Cleanup blocks have a distinct header and cannot return an Err.
        edges.extend((i, j) for j in map(int, re.findall(r"\bbb(\d+)\b", block)) if j in nodes)
        if any(line not in splits and aliases.intersection(map(int, re.findall(r"\b_(\d+)\b", line)))
               for line in block.splitlines()):
            uses.append(i)
        if "_0 = const Result::<(), signature::Error>::Err(" in block:
            errors.append(i)
    if len(nodes) != 166 or len(edges) != 199 or len(uses) != 7 or len(errors) != 2:
        raise ValueError("incomplete ML-DSA signing graph")
    return (f"def signEdges : List (Nat × Nat) := {edges}\n"
            f"def signUses : List Nat := {uses}\n"
            f"def signErrors : List Nat := {errors}\n")


def ml_operations(mir):
    check(body(mir, r"fn canonical\(_1: i32\) -> i32"), """
_3 = Shr(copy _1, const 31_i32);
_2 = BitAnd(move _3, const 8380417_i32);
_0 = Add(copy _1, move _2);
""")
    check(body(mir, r"fn center\(_1: i32\) -> i32"), """
_5 = Sub(copy _1, const 4190209_i32);
_4 = Shr(move _5, const 31_i32);
_3 = Not(move _4);
_2 = BitAnd(move _3, const 8380417_i32);
_0 = Sub(copy _1, move _2);
""")
    check(body(mir, r"fn add_mod\(_1: i32, _2: i32\) -> i32"), """
_4 = Add(copy _1, copy _2);
_3 = Sub(move _4, const 8380417_i32);
_6 = Shr(copy _3, const 31_i32);
_5 = BitAnd(move _6, const 8380417_i32);
_0 = Add(copy _3, move _5);
""")
    check(body(mir, r"fn mul_mod\(_1: i32, _2: i32\) -> i32"), """
_4 = copy _1 as u64 (IntToInt);
_5 = copy _2 as u64 (IntToInt);
_3 = Mul(move _4, move _5);
_9 = copy _3 as u128 (IntToInt);
_8 = Mul(move _9, const 8396807_u128);
_7 = Shr(move _8, const 46_i32);
_6 = move _7 as u64 (IntToInt);
_13 = Mul(copy _6, const 8380417_u64);
_12 = Sub(copy _3, move _13);
_11 = move _12 as i32 (IntToInt);
_10 = Sub(move _11, const 8380417_i32);
_15 = Shr(copy _10, const 31_i32);
_14 = BitAnd(move _15, const 8380417_i32);
_0 = Add(copy _10, move _14);
""")
    check(body(mir, r"fn div_rem\(_1: i32\) -> \(i32, i32\)"), """
_2 = Mul(const 2_i32, const GAMMA2);
_6 = copy _1 as u32 (IntToInt);
_5 = Mul(const native::polynomial::div_rem::<GAMMA2>::{constant#0}, copy _6);
_4 = Shr(move _5, const 24_i32);
_3 = move _4 as i32 (IntToInt);
_10 = copy _3 as u32 (IntToInt);
_11 = copy _2 as u32 (IntToInt);
_9 = Mul(copy _10, copy _11);
_8 = move _9 as i32 (IntToInt);
_7 = Sub(copy _1, move _8);
_14 = Sub(copy _7, copy _2);
_13 = Shr(move _14, const 31_i32);
_12 = Not(move _13);
_16 = BitAnd(copy _12, const 1_i32);
_15 = Add(copy _3, move _16);
_18 = BitAnd(copy _12, copy _2);
_17 = Sub(copy _7, move _18);
_0 = (move _15, move _17);
""")
    reciprocal = blocks(body(mir, r"div_rem::\{constant#0\}: u32 ="))
    if reciprocal != """bb0: {
_2 = const 24_i32 as u32 (IntToInt);
_3 = Lt(move _2, const 32_u32);
assert(move _3, "attempt to shift left by `{}`, which would overflow", const 24_i32) -> [success: bb1, unwind continue];
}
bb1: {
_1 = Shl(const 1_u32, const 24_i32);
_6 = MulWithOverflow(const 2_i32, const GAMMA2);
assert(!move (_6.1: bool), "attempt to compute `{} * {}`, which would overflow", const 2_i32, const GAMMA2) -> [success: bb2, unwind continue];
}
bb2: {
_5 = move (_6.0: i32);
_4 = move _5 as u32 (IntToInt);
_7 = Eq(copy _4, const 0_u32);
assert(!move _7, "attempt to divide `{}` by zero", copy _1) -> [success: bb3, unwind continue];
}
bb3: {
_0 = Div(move _1, move _4);
return;
}""":
        raise ValueError("Unexpected reciprocal initializer:\n" + reciprocal)
    return """def canonical (x : BitVec 32) : BitVec 32 := x + (x.sshiftRight 31 &&& 8380417)
def center (x : BitVec 32) : BitVec 32 := x - ((~~~ (x - 4190209).sshiftRight 31) &&& 8380417)
def addMod (a b : BitVec 32) : BitVec 32 := canonical (a + b - 8380417)
def mulMod64 (a b : BitVec 32) : BitVec 32 :=
  let product := a.signExtend 64 * b.signExtend 64
  let quotient := ((product.setWidth 128 * 8396807) >>> 46).setWidth 64
  canonical ((product - quotient * 8380417).setWidth 32 - 8380417)

def divRem (modulus : Nat) (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  let m := BitVec.ofNat 32 modulus
  let k := (BitVec.ofNat 32 (2 ^ 24 / modulus) * x) >>> 24
  let r := x - k * m
  let reduce := ~~~ (r - m).sshiftRight 31
  (k + (reduce &&& 1), r - (reduce &&& m))
"""


def slh_operations(mir):
    check(body(mir, r"fn algorithm::[^(\n]+::signature_len\(_1: &Params<N>\) -> usize"), """
_8 = copy ((*_1).2: usize);
_10 = copy ((*_1).3: usize);
_9 = Add(move _10, const 1_usize);
_7 = Mul(move _8, move _9);
_3 = Mul(move _7, const N);
_2 = Add(const N, move _3);
_5 = copy ((*_1).0: usize);
_12 = copy ((*_1).1: usize);
_11 = Mul(move _12, const N);
_6 = Add(const algorithm::Params::<N>::WOTS_BYTES, move _11);
_4 = Mul(move _5, move _6);
_0 = Add(move _2, move _4);
""")
    # The checked Rust const-evaluation body for WOTS_BYTES uses checked
    # arithmetic. Each selected width discharges its bounds in Lean.
    code = blocks(body(mir, r"const algorithm::[^\n]*::WOTS_BYTES: usize ="))
    expected = """bb0: {
_3 = MulWithOverflow(const 2_usize, const N);
assert(!move (_3.1: bool), "attempt to compute `{} * {}`, which would overflow", const 2_usize, const N) -> [success: bb1, unwind continue];
}
bb1: {
_2 = move (_3.0: usize);
_4 = AddWithOverflow(copy _2, const 3_usize);
assert(!move (_4.1: bool), "attempt to compute `{} + {}`, which would overflow", move _2, const 3_usize) -> [success: bb2, unwind continue];
}
bb2: {
_1 = move (_4.0: usize);
_5 = MulWithOverflow(copy _1, const N);
assert(!move (_5.1: bool), "attempt to compute `{} * {}`, which would overflow", move _1, const N) -> [success: bb3, unwind continue];
}
bb3: {
_0 = move (_5.0: usize);
return;
}"""
    if code != expected:
        raise ValueError("Unexpected WOTS_BYTES initializer:\n" + code)
    # The slice iterator's standard forward iteration supplies the bytes.
    # Normalize only rustc's path/line representation of the same closure.
    binding = r"\{closure@[^{}\n]+\}"
    step = body(mir, r"fn algorithm::index::\{closure#0\}\(")
    check(step, """
_4 = copy (*_3);
_5 = Shl(copy _2, const 8_i32);
_6 = copy _4 as u64 (IntToInt);
_0 = BitOr(move _5, move _6);
""")
    index = body(mir, r"fn algorithm::index\(_1: &\[u8\], _2: usize\) -> u64")
    calls = re.findall(binding, blocks(index))
    if len(calls) != 2 or calls[0] != calls[1]:
        raise ValueError("Expected a single index folding closure")
    code = blocks(index).replace(calls[0], "INDEX_STEP")
    if code != """bb0: {
_7 = PtrMetadata(copy _1);
_13 = &raw const (*_1);
_9 = copy _13 as core::ptr::NonNull<[u8]> (Transmute);
_15 = copy _9 as *mut [u8] (Transmute);
_14 = copy _15 as *mut u8 (PtrToPtr);
_8 = copy _14 as core::ptr::NonNull<u8> (Transmute);
_12 = copy _8 as *mut u8 (Transmute);
_11 = Offset(copy _12, copy _7);
_10 = copy _11 as *const u8 (PtrToPtr);
_4 = core::slice::Iter::<'_, u8> { ptr: copy _8, end_or_len: copy _10, _marker: const PhantomData::<&u8> };
_3 = <core::slice::Iter<'_, u8> as Iterator>::fold::<u64, INDEX_STEP>(move _4, const 0_u64, const ZeroSized: INDEX_STEP) -> [return: bb1, unwind continue];
}
bb1: {
_6 = Sub(const 64_usize, copy _2);
_5 = Shr(const u64::MAX, move _6);
_0 = BitAnd(copy _3, move _5);
return;
}""":
        raise ValueError("Unexpected index body:\n" + code)
    return """def signatureLen (p : SlhParams) : Nat :=
  (p.n + (p.forsTrees * (p.forsHeight + 1)) * p.n) +
    p.layers * ((2 * p.n + 3) * p.n + p.xmssHeight * p.n)

def indexStep (x : BitVec 64) (b : BitVec 8) : BitVec 64 := (x <<< 8) ||| b.setWidth 64
def indexMask (x : BitVec 64) (bits : Nat) : BitVec 64 :=
  x &&& ((BitVec.allOnes 64) >>> (64 - bits))
"""


def native_bindings(mir, family, variants):
    suffix, operations = ("Ml", ml_operations) if family == "ml-dsa" else ("Slh", slh_operations)
    return (f"module\npublic import Dsa.Native.Parameters\n@[expose] public section\n"
            f"namespace Dsa.Native.Rust{suffix}\n"
            f"{tables(mir, variants, family)}\n{operations(mir)}"
            + (ml_signing_flow(mir) if family == "ml-dsa" else "")
            + f"end Dsa.Native.Rust{suffix}\n")

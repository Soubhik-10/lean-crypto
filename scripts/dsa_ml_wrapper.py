"""Translate the normal-return paths of the ML-DSA wrapper in Rust 1.97.1 MIR.

Each rule recognizes a single control-flow shape with its argument positions
and failure edges. The generated definitions assume standard library methods,
normal returns and the explicitly modeled native calls.
"""

import re

from dsa_native_mir import ML, blocks, body, tables

IMPL = r"native::<impl at crates/ml-dsa/src/native/mod\.rs:[^>]+>::"
ALGORITHM = r"algorithm::<impl at crates/ml-dsa/src/native/algorithm\.rs:[^>]+>::"
SIG = "hybrid_array::Array<u8, <P as MlDsaParams>::SignatureSize>"
PK = "hybrid_array::Array<u8, <P as MlDsaParams>::VerifyingKeySize>"
PUBLIC = "((*_1).1: native::VerifyingKey<P>)"
FAIL = "const Result::<Infallible, signature::Error>::Err(signature::Error {{ }})"


def normal(mir, heading):
    code = blocks(body(mir, heading))
    code = re.sub(r"^bb\d+ \(cleanup\): \{.*?^}$", "", code, flags=re.M | re.S)
    # Only the unwind destination and closure source coordinates are immaterial.
    code = re.sub(r", unwind(?: continue|: bb\d+)\]", "]", code)
    code = re.sub(r"\{closure@crates/ml-dsa/src/native/mod\.rs:\d+:\d+: \d+:\d+\}", "closure", code)
    return " ".join(code.split())


def cfg(*rows, start=0):
    return " ".join(f"bb{i}: {{ {row} }}" for i, row in enumerate(rows, start))


def expect(mir, heading, *rows):
    actual = normal(mir, heading)
    if actual != cfg(*rows):
        raise ValueError(f"Unexpected ML wrapper MIR for {heading}:\n{actual}")


def method(name):
    return "fn " + IMPL + re.escape(name) + r"\("


def dispatch(mir, source):
    """Check the macro's associated widths and its concrete expanded calls."""
    for field, arg in (("VerifyingKeySize", "pk_size"), ("SignatureSize", "sig_size")):
        if source.count("type " + field + " = $" + arg + ";") != 1:
            raise ValueError("Unexpected ML associated type " + field)
    rows = re.findall(
        r"^native_params!\((MlDsa\d+), U(\d+), U(\d+), (\d+), (\d+), (\d+), ([\d_]+), "
        r"algorithm::(ML\d+)\);$", source, re.M)
    if len(rows) != len(ML) or {row[0] for row in rows} != ML.keys():
        raise ValueError("Unexpected ML dispatch inventory")
    definitions = [tables(mir, ML, "ml-dsa")]
    for name, pk, sig, k, ell, public, gamma, params in rows:
        if public != pk or ML[name] != params:
            raise ValueError("Inconsistent ML dispatch for " + name)
        gamma = gamma.replace("_", "")
        dims = f"{k}, {ell}"
        secret = f"{dims}, {pk}"
        table = "const native::algorithm::" + params
        expect(mir, method("expand") + rf"_1: &\[u8; 32\]\) -> SigningKey<{name}>",
               f"_3 = {table}; _2 = copy (_3.0: i32); _0 = Secret::<{secret}>::from_seed::<{name}>"
               "(copy _1, move _2) -> [return: bb1];", "return;")
        expect(mir, method("decode") + rf"_1: &\[u8\]\) -> Public<{dims}>",
               f"_0 = Public::<{dims}>::from_bytes(copy _1) -> [return: bb1];", "return;")
        expect(mir, method("sign") + f"_1: &Secret<{secret}>",
               f"_0 = Secret::<{secret}>::sign::<{gamma}>(copy _1, {table}, copy _2, copy _3, "
               "copy _4, copy _5, copy _6) -> [return: bb1];", "return;")
        expect(mir, method("verify") + f"_1: &Public<{dims}>",
               f"_0 = Public::<{dims}>::verify::<{gamma}>(copy _1, {table}, copy _2, copy _3, "
               "copy _4) -> [return: bb1];", "return;")
        definitions.append(f"def {name}SignatureBytes : Nat := {sig}")
    return "\n".join(definitions)


def keys(mir):
    encoded = PK.replace("as MlDsa", "as native::MlDsa")
    expect(mir, method("from_seed"), "_0 = <P as Backend>::expand(copy _1) -> [return: bb1];", "return;")
    expect(mir, method("verifying_key_ref"), f"_0 = &{PUBLIC}; return;")
    expect(mir, method("verifying_key"),
           f"_3 = &({PUBLIC}.1: <P as native::private::Backend>::Public); "
           "_2 = <<P as Backend>::Public as Clone>::clone(move _3) -> [return: bb1];",
           f"_5 = &({PUBLIC}.0: {encoded}); "
           f"_4 = <{PK} as Clone>::clone(move _5) -> [return: bb2];",
           "_0 = VerifyingKey::<P> { encoded: move _4, key: move _2 }; return;")
    expect(mir, method("as_ref"),
           f"_2 = &((*_1).0: {encoded}); "
           f"_0 = <{PK} as Deref>::deref(copy _2) -> [return: bb1];", "return;")
    expect(mir, method("try_from"),
           f"_5 = <{PK} as TryFrom<&[u8]>>::try_from(copy _1) -> [return: bb1];",
           f"_4 = Result::<{PK}, TryFromSliceError>::map_err::<signature::Error, closure>"
           "(move _5, const ZeroSized: closure) -> [return: bb2];",
           f"_3 = <Result<{PK}, signature::Error> as Try>::branch(move _4) -> [return: bb3];",
           "_6 = discriminant(_3); switchInt(move _6) -> [0: bb5, 1: bb6, otherwise: bb4];",
           "unreachable;",
           f"_7 = move ((_3 as Continue).0: {encoded}); _2 = move _7; "
           f"_11 = &_2; _10 = <{PK} as Deref>::deref(copy _11) -> [return: bb7];",
           "_0 = <Result<VerifyingKey<P>, signature::Error> as FromResidual<Result<Infallible, "
           f"signature::Error>>>::from_residual({FAIL}) -> [return: bb9];",
           "_9 = <P as Backend>::decode(copy _10) -> [return: bb8];",
           "_12 = move _2; _8 = VerifyingKey::<P> { encoded: move _12, key: move _9 }; "
           "_0 = Result::<VerifyingKey<P>, signature::Error>::Ok(move _8); goto -> bb9;", "return;")
    expect(mir, method("try_from::{closure#0}"),
           "_0 = signature::Error::new() -> [return: bb1];", "return;")
    expect(mir, method("verify_with_context"),
           "_5 = &((*_1).1: <P as native::private::Backend>::Public); "
           "_0 = <P as Backend>::verify(copy _5, copy _2, copy _3, copy _4) -> [return: bb1];", "return;")


def owned(mir, randomized):
    name = "sign_randomized" if randomized else "sign_with_context"
    n = 5 if randomized else 4
    extra = "::<R>" if randomized else ""
    args = "copy _4, " if randomized else ""
    expect(mir, method(name),
           f"_{n} = <{SIG} as Default>::default() -> [return: bb1];",
           f"_{n+4} = &mut _{n}; _{n+3} = {SIG.replace('Array<', 'Array::<')}::as_mut_slice("
           f"move _{n+4}) -> [return: bb2];",
           f"_{n+2} = SigningKey::<P>::{name}_into{extra}(copy _1, copy _2, copy _3, {args}copy _{n+3}) "
           "-> [return: bb3];",
           f"_{n+1} = <Result<(), signature::Error> as Try>::branch(move _{n+2}) -> [return: bb4];",
           f"_{n+5} = discriminant(_{n+1}); switchInt(move _{n+5}) -> [0: bb6, 1: bb7, otherwise: bb5];",
           "unreachable;",
           f"_{n+6} = move _{n}; _0 = Result::<{SIG}, signature::Error>::Ok(move _{n+6}); goto -> bb9;",
           f"_0 = <Result<{SIG}, signature::Error> as FromResidual<Result<Infallible, "
           f"signature::Error>>>::from_residual({FAIL}) -> [return: bb8];",
           f"drop(_{n}) -> [return: bb9];", "return;")


def guards(n, end):
    return (f"_{n+2} = PtrMetadata(copy _3); _{n+1} = Gt(move _{n+2}, const 255_usize); "
            f"switchInt(move _{n+1}) -> [0: bb1, otherwise: bb2];",
            f"_{n+5} = &(*_{n}); _{n+4} = PtrMetadata(move _{n+5}); _{n+3} = Ne(move _{n+4}, const "
            "<<P as native::MlDsaParams>::SignatureSize as hybrid_array::typenum::Unsigned>::USIZE); "
            f"switchInt(move _{n+3}) -> [0: bb4, otherwise: bb2];",
            f"_{n+6} = signature::Error::new() -> [return: bb3];",
            "_0 = Result::<(), signature::Error>::Err(const signature::Error {{ }}); "
            f"goto -> bb{end};")


def signing(mir):
    owned(mir, False)
    owned(mir, True)
    expect(mir, method("sign_into_inner"),
           "_6 = &((*_1).0: <P as native::private::Backend>::Secret); "
           f"_7 = &({PUBLIC}.1: <P as native::private::Backend>::Public); "
           "_0 = <P as Backend>::sign(copy _6, copy _7, copy _2, copy _3, copy _4, copy _5) "
           "-> [return: bb1];", "return;")
    expect(mir, "const " + IMPL + r"sign_with_context_into::promoted\[0\]: &\[u8; 32\]",
           "_1 = [const 0_u8; 32]; _0 = &_1; return;")
    expect(mir, method("sign_with_context_into"), *guards(4, 5),
           "_11 = const native::SigningKey::<P>::sign_with_context_into::promoted[0]; "
           "_0 = SigningKey::<P>::sign_into_inner(copy _1, copy _2, copy _3, copy _11, copy _4) "
           "-> [return: bb5];", "return;")
    expect(mir, method("sign_randomized_into"), *guards(5, 17),
           "_13 = [const 0_u8; 32]; _12 = Zeroizing::<[u8; 32]>::new(move _13) -> [return: bb5];",
           "_19 = &mut _12; _18 = <Zeroizing<[u8; 32]> as DerefMut>::deref_mut(move _19) -> [return: bb6];",
           "_17 = <[u8; 32] as IndexMut<RangeFull>>::index_mut(copy _18, const RangeFull) -> [return: bb7];",
           "_16 = <R as TryRng>::try_fill_bytes(copy _4, copy _17) -> [return: bb8];",
           "_15 = Result::<(), <R as TryRng>::Error>::map_err::<signature::Error, closure>"
           "(move _16, const ZeroSized: closure) -> [return: bb9];",
           "_14 = <Result<(), signature::Error> as Try>::branch(move _15) -> [return: bb10];",
           "_20 = discriminant(_14); switchInt(move _20) -> [0: bb12, 1: bb13, otherwise: bb11];",
           "unreachable;",
           "_22 = &_12; _21 = <Zeroizing<[u8; 32]> as Deref>::deref(copy _22) -> [return: bb15];",
           "_0 = <Result<(), signature::Error> as FromResidual<Result<Infallible, "
           f"signature::Error>>>::from_residual({FAIL}) -> [return: bb14];",
           "drop(_12) -> [return: bb17];",
           "_0 = SigningKey::<P>::sign_into_inner(copy _1, copy _2, copy _3, copy _21, copy _5) "
           "-> [return: bb16];", "drop(_12) -> [return: bb17];", "return;")
    expect(mir, method("sign_randomized_into::{closure#0}"),
           "_0 = signature::Error::new() -> [return: bb1];",
           "drop(_2) -> [return: bb2];", "return;")


def wire(mir, verify, reject):
    # Link each iterator callback by the closure coordinates in the caller.
    for i in range(3):
        heading = "fn " + ALGORITHM + rf"verify::\{{closure#{i}\}}"
        loc = re.search("^" + heading + r"\(_1: (?:&mut )?(\{closure@[^}]+\})", mir, re.M)
        if not loc or loc[1] not in verify:
            raise ValueError("Missing signature decoding callback")
        verify = verify.replace(loc[1], f"closure{i}")
    index = '"index out of bounds: the length is {} but the index is {}"'
    callback = "fn " + ALGORITHM + r"verify::\{closure#"
    expect(mir, callback + r"0\}",
           "_4 = const 0_usize; _5 = PtrMetadata(copy _2); _6 = Lt(copy _4, copy _5); "
           f"assert(move _6, {index}, move _5, copy _4) -> [success: bb1];",
           "_3 = copy (*_2)[_4]; _8 = const 1_usize; _9 = PtrMetadata(copy _2); _10 = Lt(copy _8, copy _9); "
           f"assert(move _10, {index}, move _9, copy _8) -> [success: bb2];",
           "_7 = copy (*_2)[_8]; _0 = Lt(move _3, move _7); return;")
    expect(mir, callback + r"1\}", "_3 = copy (*_2); _0 = Eq(copy _3, const 0_u8); return;")
    expect(mir, callback + r"2\}",
           "_12 = no_retag copy ((*_1).0: &i32); _5 = copy (*_12); "
           + overflow(6, "Sub", "copy _5", "copy _3", 1, keep=True),
           "_4 = move (_6.0: i32); _13 = no_retag copy ((*_1).1: &mut i32); _8 = copy (*_13); "
           "_9 = core::num::<impl i32>::abs(copy _4) -> [return: bb2];",
           "_7 = <i32 as core::cmp::Ord>::max(move _8, move _9) -> [return: bb3];",
           "_14 = no_retag copy ((*_1).1: &mut i32); (*_14) = move _7; "
           "_10 = canonical(copy _4) -> [return: bb4];",
           f"_11 = Lt(copy _2, const 256_usize); assert(move _11, {index}, const 256_usize, copy _2) "
           "-> [success: bb5];",
           "_15 = no_retag copy ((*_1).2: &mut [i32; 256]); (*_15)[_2] = move _10; return;")
    # Three split_at calls, cumulative counts, strictly increasing rows and unused padding.
    hints = cfg(
        "_34 = copy (_2.5: usize); _33 = slice::<impl [u8]>::split_at(copy _5, move _34) -> [return: bb14];",
        "_31 = copy (_33.0: &[u8]); _32 = copy (_33.1: &[u8]); " + overflow(39, "Mul", "const L", "copy _15", 15),
        "_38 = move (_39.0: usize); _37 = slice::<impl [u8]>::split_at(copy _32, move _38) -> [return: bb16];",
        "_35 = copy (_37.0: &[u8]); _36 = copy (_37.1: &[u8]); _43 = copy (_2.4: usize); "
        "_42 = slice::<impl [u8]>::split_at(copy _36, move _43) -> [return: bb17];",
        "_40 = copy (_42.0: &[u8]); _41 = copy (_42.1: &[u8]); _44 = const 0_usize; "
        "_45 = <&[u8] as IntoIterator>::into_iter(copy _41) -> [return: bb18];",
        "_46 = move _45; goto -> bb19;",
        "_48 = &mut _46; _47 = <core::slice::Iter<'_, u8> as Iterator>::next(copy _48) -> [return: bb20];",
        "_49 = discriminant(_47); switchInt(move _49) -> [0: bb23, 1: bb22, otherwise: bb21];",
        "unreachable;",
        "_50 = copy ((_47 as Some).0: &u8); _52 = copy (*_50); "
        "_51 = <usize as From<u8>>::from(move _52) -> [return: bb24];",
        "_68 = copy _44; _67 = core::ops::RangeFrom::<usize> { start: move _68 }; "
        "_66 = <[u8] as Index<core::ops::RangeFrom<usize>>>::index(copy _40, move _67) -> [return: bb33];",
        "_54 = copy _44; _53 = Lt(copy _51, move _54); switchInt(move _53) -> [0: bb25, otherwise: bb26];",
        "_56 = copy (_2.4: usize); _55 = Gt(copy _51, move _56); switchInt(move _55) -> [0: bb27, otherwise: bb26];",
        reject, "_62 = copy _44; _61 = core::ops::Range::<usize> { start: move _62, end: copy _51 }; "
        "_60 = <[u8] as Index<core::ops::Range<usize>>>::index(copy _40, move _61) -> [return: bb28];",
        "_59 = slice::<impl [u8]>::windows(copy _60, const 2_usize) -> [return: bb29];",
        "_58 = &mut _59; _57 = <Windows<'_, u8> as Iterator>::all::<closure0>"
        "(move _58, const ZeroSized: closure0) -> [return: bb30];",
        "switchInt(move _57) -> [0: bb32, otherwise: bb31];", "_44 = copy _51; goto -> bb19;", reject,
        "_65 = slice::<impl [u8]>::iter(copy _66) -> [return: bb34];",
        "_64 = &mut _65; _63 = <core::slice::Iter<'_, u8> as Iterator>::all::<closure1>"
        "(move _64, const ZeroSized: closure1) -> [return: bb35];",
        "switchInt(move _63) -> [0: bb37, otherwise: bb36];", start=13)
    response = cfg(
        "_69 = [const native::algorithm::Public::<K, L>::verify::<GAMMA2>::{constant#0}; L]; "
        "_74 = &mut _69; _73 = move _74 as &mut [native::polynomial::Poly] (PointerCoercion(Unsize, Implicit)); "
        "_72 = slice::<impl [Poly]>::iter_mut(move _73) -> [return: bb38];", reject,
        "_75 = slice::<impl [u8]>::chunks_exact(copy _35, copy _15) -> [return: bb39];",
        "_71 = <core::slice::IterMut<'_, Poly> as Iterator>::zip::<ChunksExact<'_, u8>>(move _72, move _75) "
        "-> [return: bb40];",
        "_70 = <Zip<core::slice::IterMut<'_, Poly>, ChunksExact<'_, u8>> as IntoIterator>::into_iter(move _71) "
        "-> [return: bb41];", "_76 = move _70; goto -> bb42;",
        "_78 = &mut _76; _77 = <Zip<core::slice::IterMut<'_, Poly>, ChunksExact<'_, u8>> as Iterator>::next("
        "copy _78) -> [return: bb43];",
        "_79 = discriminant(_77); switchInt(move _79) -> [0: bb45, 1: bb44, otherwise: bb21];",
        "_80 = move (((_77 as Some).0: (&mut native::polynomial::Poly, &[u8])).0: &mut native::polynomial::Poly); "
        "_81 = copy (((_77 as Some).0: (&mut native::polynomial::Poly, &[u8])).1: &[u8]); _82 = const 0_i32; "
        "_85 = &(_2.3: i32); _86 = &mut _82; _87 = &mut ((*_80).0: [i32; 256]); "
        "_84 = closure2 { params: move _85, norm: move _86, poly: move _87 }; "
        "_83 = unpack::<closure2>(copy _81, copy _10, move _84) -> [return: bb46];",
        "_96 = &((*_1).2: [u8; 64]); _95 = message_hash(copy _96, copy _3, copy _4, copy _6) -> [return: bb50];",
        "_89 = copy _82; _91 = copy (_2.3: i32); _92 = copy (_2.2: i32); "
        + overflow(93, "Sub", "copy _91", "copy _92", 47),
        "_90 = move (_93.0: i32); _88 = Ge(move _89, move _90); switchInt(move _88) -> [0: bb49, otherwise: bb48];",
        reject, "_94 = Poly::ntt(copy _80) -> [return: bb42];", start=36)
    if hints + " " + response not in verify:
        raise ValueError("Changed ML hint or response decoding")


def check_verifier(source, claims=None):
    """Match the complete verifier tail, including order of updates and both modular branches."""
    def tokens(text):
        return re.findall(r"\w+|\S", re.sub(r"//[^\n]*", "", text))

    def check(text):
        body, = re.findall(r"^        (let mu = message_hash\(&self\.tr,.*?\n)    \}", text, re.M | re.S)
        if tokens(body) != tokens("""
            let mu = message_hash(&self.tr, message, context, len);
            let mut digest = Shake256::default();
            digest.update(&mu);
            let mut c_ntt = Poly::challenge(challenge_bytes, params.tau);
            c_ntt.ntt();
            let mut start = 0;
            let mut packed = [0; N * 6 / 8];
            let w1_bits = w1_bits::<GAMMA2>();
            let packed = &mut packed[..N * w1_bits / 8];
            for (i, row) in self.matrix.iter().enumerate() {
                let mut approx = row_product(row, &z_ntt);
                approx.sub(&c_ntt.pointwise(&self.t1_ntt[i]));
                approx.intt();
                let end = usize::from(hint_counts[i]);
                let modulus = (Q - 1) / (2 * GAMMA2);
                let mut high: [u8; N] = array::from_fn(|j| decompose::<GAMMA2>(approx.0[j]).0 as u8);
                for &position in &hint_positions[start..end] {
                    let index = usize::from(position);
                    let (value, low) = decompose::<GAMMA2>(approx.0[index]);
                    high[index] = if low > 0 {
                        ((value + 1) % modulus) as u8
                    } else {
                        ((value + modulus - 1) % modulus) as u8
                    };
                }
                pack(packed, w1_bits, |j| u32::from(high[j]));
                digest.update(packed);
                start = end;
            }
            let mut expected = [0; 48];
            let expected = &mut expected[..params.challenge_len];
            digest.finalize_xof().read(expected);
            expected == challenge_bytes
        """):
            raise ValueError("Changed ML verification tail")

    for name, expected in (
        ("decompose", """let (high, remainder) = div_rem::<GAMMA2>(value + GAMMA2 - 1);
            let low = remainder - (GAMMA2 - 1);
            let wrap = i32::from(high == (Q - 1) / (2 * GAMMA2));
            (high & (wrap - 1), low - wrap)"""),
        ("w1_bits", "((Q - 1) / (2 * GAMMA2) - 1).ilog2() as usize + 1"),
        ("row_product", """let mut result = Poly::ZERO;
            for (a, b) in row.iter().zip(ntt) { result.add_pointwise(a, b); }
            result"""),
    ):
        body, = re.findall(r"^(?:const )?fn " + name + r"<[^\n]+\{\n(.*?)^\}", source, re.M | re.S)
        if tokens(body) != tokens(expected):
            raise ValueError("Changed ML verification operation: " + name)
        if claims is not None and name in ("decompose", "row_product"):
            claims.append(("ml-dsa/src/native/algorithm.rs", name, "Dsa.Native.MlVerdict." + name))
    check(source)
    for before, after in (("if low > 0", "if low < 0"),
                          ("expected == challenge_bytes", "expected[..params.challenge_len-1] == "
                           "challenge_bytes[..params.challenge_len-1]"),
                          ("approx.sub(", "approx.add("), ("digest.update(packed)", "digest.update(&mu)")):
        try:
            check(source.replace(before, after))
        except ValueError:
            continue
        raise ValueError("Accepted modified verifier: " + after)


def expansion(mir):
    expect(mir, "const " + ALGORITHM + r"from_seed::promoted\[0\]: &\[u8; 2\]",
           "_2 = const K as u8 (IntToInt); _3 = const L as u8 (IntToInt); "
           "_1 = [move _2, move _3]; _0 = &_1; return;")
    seed = normal(mir, "fn " + ALGORITHM + r"from_seed\(")
    prefix = cfg(
        "_4 = [const 0_u8; 128]; _3 = Zeroizing::<[u8; 128]>::new(move _4) -> [return: bb1];",
        "_8 = &mut _3; _7 = <Zeroizing<[u8; 128]> as DerefMut>::deref_mut(move _8) -> [return: bb2];",
        "_6 = <[u8; 128] as IndexMut<RangeFull>>::index_mut(copy _7, const RangeFull) -> [return: bb3];",
        "_12 = copy _1 as &[u8] (PointerCoercion(Unsize, Implicit)); "
        "_14 = const native::algorithm::Secret::<K, L, PK>::from_seed::<P>::promoted[0]; "
        "_13 = copy _14 as &[u8] (PointerCoercion(Unsize, Implicit)); _11 = [move _12, move _13]; "
        "_10 = &_11; _9 = copy _10 as &[&[u8]] (PointerCoercion(Unsize, Implicit)); "
        "_5 = xof(copy _6, move _9) -> [return: bb4];",
        "_20 = &_3; _19 = <Zeroizing<[u8; 128]> as Deref>::deref(move _20) -> [return: bb5];",
        "_18 = copy _19 as &[u8] (PointerCoercion(Unsize, Implicit)); "
        "_17 = slice::<impl [u8]>::split_at(move _18, const 32_usize) -> [return: bb6];",
        "_15 = copy (_17.0: &[u8]); _16 = copy (_17.1: &[u8]); "
        "_23 = slice::<impl [u8]>::split_at(copy _16, const 64_usize) -> [return: bb7];")
    if not (re.search(r"^const D: u32 = const 13_u32;$", mir, re.M)
            and re.search(r"^const N: usize = const 256_usize;$", mir, re.M)):
        raise ValueError("Changed ML polynomial dimension or rounding shift")
    expect(mir, "const T1_BYTES:",
           overflow(2, "Mul", "const native::polynomial::N", "const 10_usize", 1),
           '_1 = move (_2.0: usize); _3 = Eq(const 8_usize, const 0_usize); '
           'assert(!move _3, "attempt to divide `{}` by zero", copy _1) -> [success: bb2];',
           "_0 = Div(move _1, const 8_usize); return;")

    def closure(name, number):
        loc = re.search("^fn " + ALGORITHM + name + rf"::\{{closure#{number}\}}\(_1: &mut (\{{closure@[^}}]+\}})", mir, re.M)
        if not loc:
            raise ValueError("Missing ML key construction callback")
        return loc[1]

    decode = closure("from_bytes", 0)
    eta1, eta2, encode = (closure("from_seed", i) for i in range(3))
    rows = "Zip<core::slice::IterMut<'_, Poly>, ChunksExact<'_, u8>>"
    expect(mir, "fn " + ALGORITHM + r"from_bytes\(",
           "_5 = RangeTo::<usize> { end: const 32_usize }; "
           "_4 = <[u8] as Index<RangeTo<usize>>>::index(copy _1, move _5) -> [return: bb1];",
           "_3 = <&[u8] as TryInto<&[u8; 32]>>::try_into(copy _4) -> [return: bb2];",
           '_6 = const "fixed public key width"; '
           "_2 = Result::<&[u8; 32], TryFromSliceError>::expect(move _3, move _6) -> [return: bb3];",
           "_7 = [const native::algorithm::Public::<K, L>::from_bytes::{constant#0}; K]; _12 = &mut _7; "
           "_11 = move _12 as &mut [native::polynomial::Poly] (PointerCoercion(Unsize, Implicit)); "
           "_10 = slice::<impl [Poly]>::iter_mut(move _11) -> [return: bb4];",
           "_15 = core::ops::RangeFrom::<usize> { start: const 32_usize }; "
           "_14 = <[u8] as Index<core::ops::RangeFrom<usize>>>::index(copy _1, move _15) -> [return: bb5];",
           "_13 = slice::<impl [u8]>::chunks_exact(copy _14, const native::algorithm::T1_BYTES) -> [return: bb6];",
           "_9 = <core::slice::IterMut<'_, Poly> as Iterator>::zip::<ChunksExact<'_, u8>>(move _10, move _13) -> [return: bb7];",
           f"_8 = <{rows} as IntoIterator>::into_iter(move _9) -> [return: bb8];",
           "_16 = move _8; goto -> bb9;",
           f"_18 = &mut _16; _17 = <{rows} as Iterator>::next(copy _18) -> [return: bb10];",
           "_19 = discriminant(_17); switchInt(move _19) -> [0: bb13, 1: bb12, otherwise: bb11];",
           "unreachable;",
           "_20 = move (((_17 as Some).0: (&mut native::polynomial::Poly, &[u8])).0: &mut native::polynomial::Poly); "
           "_21 = copy (((_17 as Some).0: (&mut native::polynomial::Poly, &[u8])).1: &[u8]); "
           f"_24 = &mut ((*_20).0: [i32; 256]); _23 = {decode} {{ poly: move _24 }}; "
           f"_22 = unpack::<{decode}>(copy _21, const 10_usize, move _23) -> [return: bb14];",
           "_26 = [const 0_u8; 64]; _29 = &mut _26; "
           "_28 = copy _29 as &mut [u8] (PointerCoercion(Unsize, Implicit)); _32 = [copy _1]; _31 = &_32; "
           "_30 = copy _31 as &[&[u8]] (PointerCoercion(Unsize, Implicit)); "
           "_27 = xof(move _28, move _30) -> [return: bb15];",
           "_25 = Poly::ntt(copy _20) -> [return: bb9];",
           "_33 = matrix::<K, L>(copy _2) -> [return: bb16];",
           "_34 = move _7; _35 = copy _26; "
           "_0 = Public::<K, L> { matrix: move _33, t1_ntt: move _34, tr: move _35 }; return;")
    expect(mir, "fn " + ALGORITHM + r"from_seed::\{closure#0\}",
           "_6 = no_retag copy ((*_1).0: &&[u8; 64]); _3 = copy (*_6); _4 = copy _2 as u16 (IntToInt); "
           "_7 = no_retag copy ((*_1).1: &i32); _5 = copy (*_7); "
           "_0 = Poly::sample_eta(move _3, move _4, move _5) -> [return: bb1];", "return;")
    expect(mir, "fn " + ALGORITHM + r"from_seed::\{closure#1\}",
           "_7 = no_retag copy ((*_1).0: &[u8; 64]); " + overflow(5, "Add", "const L", "copy _2", 1, keep=True),
           "_4 = move (_5.0: usize); _3 = move _4 as u16 (IntToInt); "
           "_8 = no_retag copy ((*_1).1: &i32); _6 = copy (*_8); "
           "_0 = Poly::sample_eta(copy _7, move _3, move _6) -> [return: bb2];", "return;")

    indices = "Enumerate<Zip<core::slice::Iter<'_, [Poly; L]>, ChunksExactMut<'_, u8>>>"
    row = "(&[native::polynomial::Poly; L], &mut [u8])"
    key = PK.replace("MlDsaParams", "native::MlDsaParams")
    secret = "Zeroizing<SecretMaterial<K, L>>"
    bound = 'assert(move _{}, "index out of bounds: the length is {{}} but the index is {{}}", const K, copy _82) -> [success: bb{}];'
    construction = cfg(
        "_21 = copy (_23.0: &[u8]); _22 = copy (_23.1: &[u8]); "
        "_25 = <&[u8] as TryInto<&[u8; 64]>>::try_into(copy _21) -> [return: bb8];",
        '_26 = const "64-byte sampling seed"; '
        "_24 = Result::<&[u8; 64], TryFromSliceError>::expect(move _25, move _26) -> [return: bb9];",
        "_30 = <&[u8] as TryInto<[u8; 32]>>::try_into(copy _22) -> [return: bb10];",
        '_31 = const "32-byte signing seed"; '
        "_29 = Result::<[u8; 32], TryFromSliceError>::expect(move _30, move _31) -> [return: bb11];",
        f"_34 = &_24; _35 = &_2; _33 = {eta1} {{ rho_prime: move _34, eta: move _35 }}; "
        f"_32 = core::array::from_fn::<Poly, L, {eta1}>(move _33) -> [return: bb12];",
        f"_38 = &_2; _37 = {eta2} {{ rho_prime: copy _24, eta: move _38 }}; "
        f"_36 = core::array::from_fn::<Poly, K, {eta2}>(move _37) -> [return: bb13];",
        "_39 = [const native::algorithm::Secret::<K, L, PK>::from_seed::<P>::{constant#3}; K]; "
        "_28 = SecretMaterial::<K, L> { k: move _29, s1_ntt: move _32, s2_ntt: move _36, t0_ntt: move _39 }; "
        "_27 = Zeroizing::<SecretMaterial<K, L>>::new(move _28) -> [return: bb14];",
        f"_43 = &mut _27; _42 = <{secret} as DerefMut>::deref_mut(move _43) -> [return: bb15];",
        "_41 = &mut ((*_42).1: [native::polynomial::Poly; L]); "
        "_40 = <&mut [Poly; L] as IntoIterator>::into_iter(move _41) -> [return: bb16];",
        "_44 = move _40; goto -> bb17;",
        "_46 = &mut _44; _45 = <core::slice::IterMut<'_, Poly> as Iterator>::next(copy _46) -> [return: bb18];",
        "_47 = discriminant(_45); switchInt(move _47) -> [0: bb21, 1: bb20, otherwise: bb19];",
        "unreachable;",
        "_48 = move ((_45 as Some).0: &mut native::polynomial::Poly); _49 = Poly::ntt(copy _48) -> [return: bb64];",
        "_54 = <&[u8] as TryInto<&[u8; 32]>>::try_into(copy _15) -> [return: bb22];",
        '_55 = const "32-byte matrix seed"; '
        "_53 = Result::<&[u8; 32], TryFromSliceError>::expect(move _54, move _55) -> [return: bb23];",
        "_52 = matrix::<K, L>(move _53) -> [return: bb24];",
        "_56 = [const native::algorithm::Secret::<K, L, PK>::from_seed::<P>::{constant#5}; K]; "
        "_57 = [const 0_u8; 64]; _51 = Public::<K, L> { matrix: move _52, t1_ntt: move _56, tr: move _57 }; "
        f"_59 = [const 0_u8; PK]; _58 = <[u8; PK] as Into<{PK}>>::into(move _59) -> [return: bb25];",
        "_50 = VerifyingKey::<P> { encoded: move _58, key: move _51 }; _63 = &mut (_50.1: native::algorithm::Public<K, L>); "
        "_60 = &mut ((*_63).0: [[native::polynomial::Poly; L]; K]); _61 = &mut ((*_63).1: [native::polynomial::Poly; K]); "
        f"_62 = &mut ((*_63).2: [u8; 64]); _66 = &mut (_50.0: {key}); _67 = RangeTo::<usize> {{ end: const 32_usize }}; "
        f"_65 = <{PK} as IndexMut<RangeTo<usize>>>::index_mut(move _66, move _67) -> [return: bb26];",
        "_64 = slice::<impl [u8]>::copy_from_slice(copy _65, copy _15) -> [return: bb27];",
        "_73 = &(*_60); _72 = move _73 as &[[native::polynomial::Poly; L]] (PointerCoercion(Unsize, Implicit)); "
        "_71 = slice::<impl [[Poly; L]]>::iter(move _72) -> [return: bb28];",
        f"_76 = &mut (_50.0: {key}); _77 = core::ops::RangeFrom::<usize> {{ start: const 32_usize }}; "
        f"_75 = <{PK} as IndexMut<core::ops::RangeFrom<usize>>>::index_mut(move _76, move _77) -> [return: bb29];",
        "_74 = slice::<impl [u8]>::chunks_exact_mut(copy _75, const native::algorithm::T1_BYTES) -> [return: bb30];",
        "_70 = <core::slice::Iter<'_, [Poly; L]> as Iterator>::zip::<ChunksExactMut<'_, u8>>(move _71, move _74) -> [return: bb31];",
        "_69 = <Zip<core::slice::Iter<'_, [Poly; L]>, ChunksExactMut<'_, u8>> as Iterator>::enumerate(move _70) -> [return: bb32];",
        f"_68 = <{indices} as IntoIterator>::into_iter(move _69) -> [return: bb33];",
        "_78 = move _68; goto -> bb34;",
        f"_80 = &mut _78; _79 = <{indices} as Iterator>::next(copy _80) -> [return: bb35];",
        "_81 = discriminant(_79); switchInt(move _81) -> [0: bb37, 1: bb36, otherwise: bb19];",
        f"_82 = copy (((_79 as Some).0: (usize, {row})).0: usize); "
        f"_83 = copy ((((_79 as Some).0: (usize, {row})).1: {row}).0: &[native::polynomial::Poly; L]); "
        f"_84 = move ((((_79 as Some).0: (usize, {row})).1: {row}).1: &mut [u8]); "
        f"_89 = &_27; _88 = <{secret} as Deref>::deref(move _89) -> [return: bb38];",
        f"_119 = copy _62 as &mut [u8] (PointerCoercion(Unsize, Implicit)); _124 = &(_50.0: {key}); "
        f"_123 = <{PK} as Deref>::deref(copy _124) -> [return: bb56];",
        "_87 = &((*_88).1: [native::polynomial::Poly; L]); _86 = row_product::<L>(copy _83, copy _87) -> [return: bb39];",
        "_85 = Zeroizing::<Poly>::new(move _86) -> [return: bb40];",
        "_92 = &mut _85; _91 = <Zeroizing<Poly> as DerefMut>::deref_mut(move _92) -> [return: bb41];",
        "_90 = Poly::intt(copy _91) -> [return: bb42];",
        "_95 = &mut _85; _94 = <Zeroizing<Poly> as DerefMut>::deref_mut(move _95) -> [return: bb43];",
        f"_98 = &_27; _97 = <{secret} as Deref>::deref(move _98) -> [return: bb44];",
        "_99 = Lt(copy _82, const K); " + bound.format(99, 45),
        "_96 = &((*_97).2: [native::polynomial::Poly; K])[_82]; _93 = Poly::add(copy _94, copy _96) -> [return: bb46];",
        "_102 = &_85; _103 = &_82; _104 = &mut _27; "
        f"_101 = {encode} {{ t: move _102, t1_ntt: copy _61, i: move _103, secret: move _104 }}; "
        f"_100 = pack::<{encode}>(copy _84, const 10_usize, move _101) -> [return: bb47];",
        "_107 = Lt(copy _82, const K); " + bound.format(107, 48),
        "_106 = &mut (*_61)[_82]; _105 = Poly::ntt(move _106) -> [return: bb49];",
        f"_111 = &mut _27; _110 = <{secret} as DerefMut>::deref_mut(move _111) -> [return: bb50];",
        "_112 = Lt(copy _82, const K); " + bound.format(112, 51),
        "_109 = &mut ((*_110).3: [native::polynomial::Poly; K])[_82]; _108 = Poly::ntt(move _109) -> [return: bb52];",
        f"_116 = &mut _27; _115 = <{secret} as DerefMut>::deref_mut(move _116) -> [return: bb53];",
        "_117 = Lt(copy _82, const K); " + bound.format(117, 54),
        "_114 = &mut ((*_115).2: [native::polynomial::Poly; K])[_82]; _113 = Poly::ntt(move _114) -> [return: bb55];",
        "drop(_85) -> [return: bb34];",
        "_122 = [copy _123]; _121 = &_122; _120 = copy _121 as &[&[u8]] (PointerCoercion(Unsize, Implicit)); "
        "_118 = xof(move _119, move _120) -> [return: bb57];",
        "_126 = move _27; _125 = Secret::<K, L, PK> { secret: move _126 }; _127 = move _50; "
        "_0 = SigningKey::<P> { secret: move _125, public: move _127 }; drop(_3) -> [return: bb58];",
        "return;", start=7)
    if seed != " ".join((prefix, construction, cfg("goto -> bb17;", start=64))):
        raise ValueError("Changed ML key construction")
    index = '"index out of bounds: the length is {} but the index is {}"'

    def bounds(n, value, size, bb):
        return (f"_{n} = Lt(copy _{value}, const {size}); assert(move _{n}, {index}, const {size}, "
                f"copy _{value}) -> [success: bb{bb}];")

    def shift(n, side, bb, amount="const native::algorithm::D"):
        return (f"_{n} = Lt({amount}, const 32_u32); assert(move _{n}, "
                f'"attempt to shift {side} by `{{}}`, which would overflow", {amount}) -> [success: bb{bb}];')

    expect(mir, "fn " + ALGORITHM + r"from_bytes::\{closure#0\}",
           shift(4, "left", 1), bounds(5, 2, "256_usize", 2),
           "_6 = no_retag copy ((*_1).0: &mut [i32; 256]); "
           "(*_6)[_2] = Shl(copy _3, const native::algorithm::D); return;")
    t = "zeroize::Zeroizing<native::polynomial::Poly>"
    material = "zeroize::Zeroizing<native::algorithm::SecretMaterial<K, L>>"
    expect(mir, "fn " + ALGORITHM + r"from_seed::\{closure#2\}",
           f"_31 = no_retag copy ((*_1).0: &{t}); "
           "_7 = <Zeroizing<Poly> as Deref>::deref(copy _31) -> [return: bb1];",
           bounds(8, 2, "256_usize", 2),
           "_6 = copy ((*_7).0: [i32; 256])[_2]; "
           + overflow(11, "Sub", "const native::algorithm::D", "const 1_u32", 3),
           "_10 = move (_11.0: u32); " + shift(12, "left", 4, "copy _10"),
           "_9 = Shl(const 1_i32, move _10); " + overflow(13, "Add", "copy _6", "copy _9", 5),
           "_5 = move (_13.0: i32); " + overflow(14, "Sub", "copy _5", "const 1_i32", 6),
           "_4 = move (_14.0: i32); " + shift(15, "right", 7),
           "_3 = Shr(move _4, const native::algorithm::D); " + shift(17, "left", 8),
           "_16 = Shl(copy _3, const native::algorithm::D); "
           "_32 = no_retag copy ((*_1).2: &usize); _18 = copy (*_32); " + bounds(19, 18, "K", 9),
           bounds(20, 2, "256_usize", 10),
           "_33 = no_retag copy ((*_1).1: &mut [native::polynomial::Poly; K]); "
           f"((*_33)[_18].0: [i32; 256])[_2] = copy _16; _34 = no_retag copy ((*_1).0: &{t}); "
           "_24 = <Zeroizing<Poly> as Deref>::deref(copy _34) -> [return: bb11];",
           bounds(25, 2, "256_usize", 12),
           "_23 = copy ((*_24).0: [i32; 256])[_2]; " + overflow(26, "Sub", "copy _23", "copy _16", 13, keep=True),
           "_22 = move (_26.0: i32); _21 = canonical(move _22) -> [return: bb14];",
           f"_35 = no_retag copy ((*_1).3: &mut {material}); "
           "_27 = <Zeroizing<SecretMaterial<K, L>> as DerefMut>::deref_mut(copy _35) -> [return: bb15];",
           "_36 = no_retag copy ((*_1).2: &usize); _28 = copy (*_36); " + bounds(29, 28, "K", 16),
           bounds(30, 2, "256_usize", 17),
           "(((*_27).3: [native::polynomial::Poly; K])[_28].0: [i32; 256])[_2] = move _21; "
           "_0 = copy _3 as u32 (IntToInt); return;")


def overflow(dst, op, lhs, rhs, bb, *, keep=False):
    symbol = {"Add": "+", "Sub": "-", "Mul": "*"}[op]
    first = lhs if op == "Mul" else lhs.replace("copy ", "move ")
    diagnostic = rhs if op == "Mul" or keep else rhs.replace("copy ", "move ")
    return (f"_{dst} = {op}WithOverflow({lhs}, {rhs}); "
            f'assert(!move (_{dst}.1: bool), "attempt to compute `{{}} {symbol} {{}}`, which would overflow", '
            f"{first}, {diagnostic}) -> [success: bb{bb}];")


def native(mir):
    expect(mir, r"fn message_hash\(",
           "_5 = [const 0_u8; 64]; _8 = &mut _5; "
           "_7 = copy _8 as &mut [u8] (PointerCoercion(Unsize, Implicit)); "
           "_12 = copy _1 as &[u8] (PointerCoercion(Unsize, Implicit)); "
           "_15 = [const 0_u8, copy _4]; _14 = &_15; "
           "_13 = copy _14 as &[u8] (PointerCoercion(Unsize, Implicit)); "
           "_11 = [move _12, move _13, copy _3, copy _2]; _10 = &_11; "
           "_9 = copy _10 as &[&[u8]] (PointerCoercion(Unsize, Implicit)); "
           "_6 = xof(move _7, move _9) -> [return: bb1];", "_0 = copy _5; return;")
    if not re.search(r"^const N: usize = const 256_usize;$", mir, re.M):
        raise ValueError("Unexpected polynomial dimension")
    verify = normal(mir, "fn " + ALGORITHM + r"verify\(_1: &Public<K, L>")
    reject = "_0 = const false; goto -> bb105;"
    guards = cfg(
        "_207 = const false; _8 = PtrMetadata(copy _4); "
        "_7 = <u8 as TryFrom<usize>>::try_from(move _8) -> [return: bb1];",
        "_9 = discriminant(_7); switchInt(move _9) -> [0: bb2, 1: bb3, otherwise: bb21];",
        "_6 = copy ((_7 as Ok).0: u8); _13 = copy (_2.3: i32); "
        "_12 = core::num::<impl i32>::ilog2(move _13) -> [return: bb4];", reject,
        "_11 = move _12 as usize (IntToInt); " + overflow(14, "Add", "copy _11", "const 1_usize", 5),
        "_10 = move (_14.0: usize); " + overflow(17, "Mul", "const native::polynomial::N", "copy _10", 6),
        '_16 = move (_17.0: usize); _18 = Eq(const 8_usize, const 0_usize); '
        'assert(!move _18, "attempt to divide `{}` by zero", copy _16) -> [success: bb7];',
        "_15 = Div(move _16, const 8_usize); _20 = PtrMetadata(copy _5); _24 = copy (_2.5: usize); "
        + overflow(26, "Mul", "const L", "copy _15", 8),
        "_25 = move (_26.0: usize); " + overflow(27, "Add", "copy _24", "copy _25", 9),
        "_23 = move (_27.0: usize); _28 = copy (_2.4: usize); " + overflow(29, "Add", "copy _23", "copy _28", 10),
        "_22 = move (_29.0: usize); " + overflow(30, "Add", "copy _22", "const K", 11),
        "_21 = move (_30.0: usize); _19 = Ne(move _20, move _21); "
        "switchInt(move _19) -> [0: bb13, otherwise: bb12];", reject)
    if not verify.startswith(guards + " bb13: ") or not verify.endswith("bb105: { return; }"):
        raise ValueError("Changed ML verification context or length check")
    wire(mir, verify, reject)
    sign = normal(mir, "fn " + ALGORITHM + r"sign\(_1: &Secret<K, L, PK>")
    attempts = cfg(
        "_60 = <usize as From<u16>>::from(const core::num::<impl u16>::MAX) -> [return: bb22];",
        overflow(61, "Add", "copy _60", "const 1_usize", 23),
        "_59 = move (_61.0: usize); " + overflow(62, "Sub", "copy _59", "const L", 24),
        "_58 = move (_62.0: usize); _57 = core::ops::RangeInclusive::<usize>::new("
        "const 0_usize, move _58) -> [return: bb25];",
        "_56 = <core::ops::RangeInclusive<usize> as Iterator>::step_by(move _57, const L) -> [return: bb26];",
        "_55 = <StepBy<core::ops::RangeInclusive<usize>> as IntoIterator>::into_iter(move _56) -> [return: bb27];",
        "_63 = move _55; goto -> bb28;",
        "_65 = &mut _63; _64 = <StepBy<core::ops::RangeInclusive<usize>> as Iterator>::next("
        "copy _65) -> [return: bb29];",
        "_66 = discriminant(_64); switchInt(move _66) -> [0: bb31, 1: bb30, otherwise: bb4];", start=21)
    if (attempts not in sign or cfg("_383 = signature::Error::new() -> [return: bb217];", start=31) not in sign
            or cfg("_0 = Result::<(), signature::Error>::Err(const signature::Error {{ }}); "
                   "drop(_16) -> [return: bb224];", start=217) not in sign
            or cfg("return;", start=224) not in sign):
        raise ValueError("Changed ML signing nonce iterator or exhaustion path")


def signing_loop(mir):
    """Project the normal signing path. Release MIR checks the full enclosing CFG separately."""
    heading = "fn " + ALGORITHM + "sign"
    sign = normal(mir, heading + r"\(_1: &Secret<K, L, PK>")
    callbacks = [normal(mir, heading + rf"::\{{closure#{i}\}}\(") for i in range(1, 4)]

    def require(code, *parts):
        for part in parts:
            if code.count(part) != 1:
                raise ValueError("Changed ML signing operation: " + part)

    # tr, message, context, len. Seed K || rnd || mu. Build A*y by columns.
    require(sign, "_15 = &((*_3).2: [u8; 64]); _14 = message_hash(copy _15, copy _4, copy _5, copy _13)",
            "_26 = &((*_27).0: [u8; 32]); _25 = copy _26", "_29 = copy _6 as &[u8]",
            "_31 = &_14; _30 = copy _31", "_24 = [move _25, move _29, move _30]",
            "_18 = xof(copy _19, move _22)", "_67 = copy ((_64 as Some).0: usize); _71 = &_16; "
            "_72 = &_67; _73 = &(_2.3: i32);", "{ mask_seed: move _71, nonce: move _72, params: move _73 }",
            "Poly::ntt(copy _98)", "_106 = &((*_3).0:", "_114 = &(*_112)[_88]",
            "Poly::add_pointwise(copy _111, copy _114, copy _116)", "Poly::intt(copy _125)")
    require(callbacks[0], "_7 = AddWithOverflow(copy _6, copy _2)", "_4 = move _5 as u16 (IntToInt)",
            "_0 = Poly::sample_mask(copy _3, move _4, move _8)")

    # mu || packed high parts, then c*s1, c*s2 and c*t0 with inverse transforms.
    require(sign, "_131 = &_14; _130 = copy _131", "Update>::update(move _129, move _130)",
            "(copy _134, copy _54, move _153)", "_156 = &(*_134)", "Update>::update(move _155, move _156)",
            "_163 = copy (_2.5: usize)", "XofReader>::read(move _165, copy _159)",
            "_170 = &(*_159); _171 = copy (_2.1: usize); _169 = Poly::challenge(move _170, move _171)",
            "Poly::ntt(copy _173)", "_182 = &((*_183).1:", "_222 = &((*_223).2:", "_269 = &((*_270).3:",
            "Poly::pointwise(copy _193, copy _190)", "Poly::intt(copy _196)", "Poly::add(copy _189, copy _199)",
            "Poly::pointwise(copy _233, copy _230)", "Poly::intt(copy _236)", "Poly::sub(copy _229, copy _239)",
            "Poly::pointwise(copy _281, copy _278)", "Poly::intt(copy _284)")
    require(callbacks[1], "_4 = decompose::<GAMMA2>(move _5)", "_3 = copy (_4.0: i32)")

    require(sign, "_175 = const 0_u32", "_211 = center(copy _207)", "_210 = core::num::<impl i32>::abs(move _211)",
            "_213 = copy (_2.3: i32); _214 = copy (_2.2: i32); _215 = SubWithOverflow(copy _213, copy _214)",
            "_212 = move (_215.0: i32); _209 = Ge(move _210, move _212)",
            "_252 = decompose::<GAMMA2>(copy _247)", "_251 = copy (_252.1: i32); _250 = core::num::<impl i32>::abs(move _251)",
            "_254 = copy (_2.2: i32); _255 = SubWithOverflow(const GAMMA2, copy _254)",
            "_253 = move (_255.0: i32); _249 = Ge(move _250, move _253)",
            "_309 = center(copy _305)", "_308 = core::num::<impl i32>::abs(move _309)",
            "_307 = Ge(move _308, const GAMMA2)", "_317 = AddWithOverflow(copy _304, copy _305)",
            "_318 = SubWithOverflow(copy _316, const native::polynomial::Q)", "_314 = canonical(move _315)",
            "_311 = decompose::<GAMMA2>(copy _304)", "_310 = copy (_311.0: i32)",
            "_313 = decompose::<GAMMA2>(move _314)", "_312 = copy (_313.0: i32); _320 = Ne(copy _310, copy _312)",
            "_319 = <u8 as From<bool>>::from(move _320)", "(*_303) = move _319; _322 = copy (*_303)",
            "_261 = const 0_usize", "_323 = AddWithOverflow(copy _261, copy _321)",
            "_261 = move (_323.0: usize)", "_327 = copy _261; _328 = copy (_2.4: usize); _326 = Gt(move _327, move _328)",
            "_257 = copy _175; _256 = Ne(move _257, const 0_u32); switchInt(move _256) -> [0: bb139, otherwise: bb212]",
            "_325 = copy _175; _324 = Ne(move _325, const 0_u32); switchInt(move _324) -> [0: bb178, otherwise: bb211]",
            "switchInt(move _326) -> [0: bb179, otherwise: bb211]", "drop(_68) -> [return: bb28]")
    for flag in (208, 248, 306):
        require(sign, f"_{flag} = <u32 as From<bool>>::from(move _{flag + 1})",
                f"_175 = BitOr(copy _175, move _{flag})")

    # Only the three splits and tuple projections may mention the output on
    # a path avoiding the success edge of the weight check.
    aliases = {7}
    for pair, parent, left, right in [(34, 7, 32, 33), (47, 33, 45, 46), (52, 46, 50, 51)]:
        aliases.update((pair, left, right))
        for part in (f"_{pair} = slice::<impl [u8]>::split_at_mut(copy _{parent},",
                     f"_{left} = move (_{pair}.0: &mut [u8]);", f"_{right} = move (_{pair}.1: &mut [u8]);"):
            require(sign, part)
            sign = sign.replace(part, "")
    blocks = {int(i): text for i, text in re.findall(r"bb(\d+): \{ (.*?) \}(?= bb\d+: \{|$)", sign)}
    todo, visited = [0], set()
    while todo:
        i = todo.pop()
        if i in visited:
            continue
        visited.add(i)
        block = blocks[i]
        todo.extend(j for j in map(int, re.findall(r"\bbb(\d+)\b", block)) if (i, j) != (178, 179))
        if aliases.intersection(map(int, re.findall(r"\b_(\d+)\b", block))):
            raise ValueError("ML signing can touch output before acceptance")

    require(sign, "chunks_exact_mut(copy _45, copy _41)", "(copy _341, copy _36, move _343)",
            "copy_from_slice(copy _32, move _346)", "_346 = &(*_159)", "_347 = const 0_usize",
            "_371 = Ne(move _372, const 0_u8)", "(*_50)[_373] = copy _369 as u8 (IntToInt)",
            "_377 = AddWithOverflow(copy _347, const 1_usize)", "_378 = copy _347; (*_360) = move _378 as u8",
            "fill(copy _380, const 0_u8)", "_0 = Result::<(), signature::Error>::Ok(const ())")
    require(callbacks[2], "_5 = center(move _6)", "_8 = SubWithOverflow(copy _4, copy _5)",
            "_0 = move _3 as u32 (IntToInt)")


def packing(mir):
    """Match every normal block of both width switches and their u128 group loops."""
    widths = [4, 6, 10, 18, 20]
    shapes = {}
    for operation in ("pack", "unpack"):
        pack = operation == "pack"
        callback = "impl FnMut(usize) -> u32" if pack else "impl FnMut(usize, i32)"
        code = normal(mir, rf"fn {operation}\(")
        branches = []
        for bb, width in enumerate(reversed(widths), start=2):
            call = re.search(rf"{operation}::group::<{width}, (\d+), (\d+), ", code)
            if not call or (width in shapes and shapes[width] != call.groups()):
                raise ValueError("Inconsistent ML pack and unpack widths")
            shapes[width] = call.groups()
            arg = 10 - bb
            branches.append(f"_{arg} = &mut _3; _0 = {operation}::group::<{width}, {call[1]}, "
                            f"{call[2]}, {callback}>(copy _1, copy _{arg}) -> [return: bb{bb+10}];")
        initial = cfg(
            "switchInt(copy _2) -> [4: bb6, 6: bb5, 10: bb4, 18: bb3, 20: bb2, otherwise: bb1];",
            """_10 = Arguments::<'_>::from_str_nonconst(const "internal error: entered unreachable code: fixed encoding width") -> [return: bb7];""",
            *branches,
            "_9 = panic_fmt(move _10) -> bb10;", "drop(_3) -> [return: bb9];", "return;")
        if code != initial + " " + cfg(*(["goto -> bb8;"] * len(widths)), start=12):
            raise ValueError("Changed ML packing dispatch: " + operation)

        chunks = "chunks_exact_mut" if pack else "chunks_exact"
        chunk = "ChunksExactMut<'_, u8>" if pack else "ChunksExact<'_, u8>"
        ref, access = ("&mut [u8]", "move") if pack else ("&[u8]", "copy")
        common = [
            f"_5 = slice::<impl [u8]>::{chunks}(copy _1, const BYTES) -> [return: bb1];",
            f"_4 = <{chunk} as Iterator>::enumerate(move _5) -> [return: bb2];",
            f"_3 = <Enumerate<{chunk}> as IntoIterator>::into_iter(move _4) -> [return: bb3];",
            "_6 = move _3; goto -> bb4;",
            f"_8 = &mut _6; _7 = <Enumerate<{chunk}> as Iterator>::next(copy _8) -> [return: bb5];",
            "_9 = discriminant(_7); switchInt(move _9) -> [0: bb8, 1: bb7, otherwise: bb6];",
            "unreachable;",
        ]
        row = (f"_10 = copy (((_7 as Some).0: (usize, {ref})).0: usize); "
               f"_11 = {access} (((_7 as Some).0: (usize, {ref})).1: {ref}); ")
        indices = "core::ops::Range::<usize> { start: const 0_usize, end: const COEFFICIENTS }; "
        heading = rf"fn {operation}::group\("
        if pack:
            expect(mir, heading, *common,
                   row + "_12 = const 0_u128; _14 = " + indices
                   + "_13 = <core::ops::Range<usize> as IntoIterator>::into_iter(move _14) -> [return: bb9];",
                   "return;", "_15 = move _13; goto -> bb10;",
                   "_17 = &mut _15; _16 = <core::ops::Range<usize> as Iterator>::next(copy _17) -> [return: bb11];",
                   "_18 = discriminant(_16); switchInt(move _18) -> [0: bb13, 1: bb12, otherwise: bb6];",
                   "_19 = copy ((_16 as Some).0: usize); " + overflow(26, "Mul", "copy _10", "const COEFFICIENTS", 14),
                   "_35 = copy _12; _34 = core::num::<impl u128>::to_le_bytes(move _35) -> [return: bb20];",
                   "_25 = move (_26.0: usize); " + overflow(27, "Add", "copy _25", "copy _19", 15, keep=True),
                   "_24 = move (_27.0: usize); _23 = (move _24,); "
                   f"_22 = <{callback} as FnMut<(usize,)>>::call_mut(copy _2, move _23) -> [return: bb16];",
                   "_21 = <u128 as From<u32>>::from(move _22) -> [return: bb17];",
                   overflow(29, "Mul", "copy _19", "const BITS", 18),
                   "_28 = move (_29.0: usize); _30 = Lt(copy _28, const 128_usize); "
                   'assert(move _30, "attempt to shift left by `{}`, which would overflow", copy _28) -> [success: bb19];',
                   "_20 = Shl(move _21, move _28); _12 = BitOr(copy _12, move _20); goto -> bb10;",
                   "_33 = &_34; _36 = RangeTo::<usize> { end: const BYTES }; "
                   "_32 = <[u8; 16] as Index<RangeTo<usize>>>::index(move _33, move _36) -> [return: bb21];",
                   "_31 = slice::<impl [u8]>::copy_from_slice(copy _11, copy _32) -> [return: bb4];")
        else:
            expect(mir, heading, *common,
                   row + "_12 = [const 0_u8; 16]; _15 = &mut _12; _16 = RangeTo::<usize> { end: const BYTES }; "
                   "_14 = <[u8; 16] as IndexMut<RangeTo<usize>>>::index_mut(move _15, move _16) -> [return: bb9];",
                   "return;", "_13 = slice::<impl [u8]>::copy_from_slice(copy _14, copy _11) -> [return: bb10];",
                   "_18 = copy _12; _17 = core::num::<impl u128>::from_le_bytes(move _18) -> [return: bb11];",
                   "_20 = " + indices + "_19 = <core::ops::Range<usize> as IntoIterator>::into_iter(move _20) -> [return: bb12];",
                   "_21 = move _19; goto -> bb13;",
                   "_23 = &mut _21; _22 = <core::ops::Range<usize> as Iterator>::next(copy _23) -> [return: bb14];",
                   "_24 = discriminant(_22); switchInt(move _24) -> [0: bb4, 1: bb15, otherwise: bb6];",
                   "_25 = copy ((_22 as Some).0: usize); " + overflow(30, "Mul", "copy _10", "const COEFFICIENTS", 16),
                   "_29 = move (_30.0: usize); " + overflow(31, "Add", "copy _29", "copy _25", 17, keep=True),
                   "_28 = move (_31.0: usize); " + overflow(36, "Mul", "copy _25", "const BITS", 18),
                   "_35 = move (_36.0: usize); _37 = Lt(copy _35, const 128_usize); "
                   'assert(move _37, "attempt to shift right by `{}`, which would overflow", copy _35) -> [success: bb19];',
                   "_34 = Shr(copy _17, move _35); _40 = Lt(const BITS, const 128_usize); "
                   'assert(move _40, "attempt to shift left by `{}`, which would overflow", const BITS) -> [success: bb20];',
                   "_39 = Shl(const 1_u128, const BITS); " + overflow(41, "Sub", "copy _39", "const 1_u128", 21),
                   "_38 = move (_41.0: u128); _33 = BitAnd(move _34, move _38); "
                   "_32 = move _33 as i32 (IntToInt); _27 = (move _28, move _32); "
                   f"_26 = <{callback} as FnMut<(usize, i32)>>::call_mut(copy _2, move _27) -> [return: bb13];")
    return "\n".join(f"  | {w} => ({shapes[w][0]}, {shapes[w][1]})" for w in widths)


def transform_schedule(src, claims=None):
    """Bind both polynomial implementations and emit the two unrolled Rust schedules."""
    poly = (src / "native/polynomial.rs").read_text(encoding="utf-8")
    algorithm = (src / "native/algorithm.rs").read_text(encoding="utf-8")

    def tokens(text):
        return re.findall(r"\w+|\S", re.sub(r"//[^\n]*", "", text))

    def check(source, rows):
        dims, = re.findall(r"^pub\(crate\) const N:.*?^pub\(crate\) const Q:.*?;", source, re.M | re.S)
        if tokens(dims) != tokens("pub(crate) const N: usize = 256; pub(crate) const Q: i32 = 8_380_417;"):
            raise ValueError("Changed polynomial dimensions")
        row, = re.findall(r"^fn row_product<.*?^}", rows, re.M | re.S)
        if tokens(row) != tokens("""
            fn row_product<const L: usize>(row: &[Poly; L], ntt: &[Poly; L]) -> Poly {
                let mut result = Poly::ZERO;
                for (a,b) in row.iter().zip(ntt) { result.add_pointwise(a,b); }
                result
            }"""):
            raise ValueError("Changed ML row product")

        block, = re.findall(r"^struct Twiddle \{.*?(?=^    pub\(crate\) fn sub\()", source, re.M | re.S)
        widths = [list(map(int, re.findall(r"self\." + op + r"_layer::<([0-9]+)>\(\);", block)))
                  for op in ("ntt", "intt")]
        calls = [" ".join(f"self.{op}_layer::<{h}>();" for h in hs)
                 for op, hs in zip(("ntt", "intt"), widths)]
        if tokens(block) != tokens("""
            struct Twiddle { value:i32, #[cfg(target_pointer_width="64")] reciprocal:u32, }
            impl Twiddle {
                const fn new(value:i32) -> Self {
                    Self { value, #[cfg(target_pointer_width="64")]
                        reciprocal: (((value as u64)<<32)/Q as u64) as u32, }
                }
                #[inline] const fn multiply(self, x:i32) -> i32 {
                    #[cfg(target_pointer_width="64")] {
                        let q = ((x as u64 * self.reciprocal as u64)>>32) as u32;
                        let remainder = (x as u32).wrapping_mul(self.value as u32)
                            .wrapping_sub(q.wrapping_mul(Q as u32));
                        canonical(remainder as i32 - Q)
                    }
                    #[cfg(not(target_pointer_width="64"))] { mul_mod(self.value, x) }
                }
            }
            const ZETAS:[Twiddle;N] = {
                let mut zetas = [Twiddle::new(0);N]; let mut power = 1; let mut k = 0;
                while k < N {
                    zetas[(k as u8).reverse_bits() as usize] = Twiddle::new(power);
                    power = ((power as i64 * 1753) % Q as i64) as i32; k += 1;
                }
                zetas
            };
            impl Poly {
                pub(crate) const ZERO: Self = Self([0;N]);
                #[inline(always)] fn ntt_layer<const HALF:usize>(&mut self) {
                    let start = N/(2*HALF);
                    for (i,block) in self.0.chunks_exact_mut(2*HALF).enumerate() {
                        let (lo,hi) = block.split_at_mut(HALF); let zeta = ZETAS[start+i];
                        for (a,b) in lo.iter_mut().zip(hi) {
                            let t = zeta.multiply(*b); *b = canonical(*a-t); *a = add_mod(*a,t);
                        }
                    }
                }
                pub(crate) fn ntt(&mut self) { """ + calls[0] + """ }
                #[inline(always)] fn intt_layer<const HALF:usize>(&mut self) {
                    let end = N/HALF-1;
                    for (i,block) in self.0.chunks_exact_mut(2*HALF).enumerate() {
                        let (lo,hi) = block.split_at_mut(HALF); let zeta = ZETAS[end-i];
                        for (a,b) in lo.iter_mut().zip(hi) {
                            let t = *a; *a = add_mod(t,*b); *b = zeta.multiply(canonical(*b-t));
                        }
                    }
                }
                pub(crate) fn intt(&mut self) { """ + calls[1] + """
                    const INV_N:i32 = 8_347_681;
                    const SCALE:Twiddle = Twiddle::new(INV_N);
                    const SCALE_ZETA:Twiddle =
                        Twiddle::new(((INV_N as i64 * ZETAS[1].value as i64) % Q as i64) as i32);
                    let (lo,hi) = self.0.split_at_mut(N/2);
                    for (a,b) in lo.iter_mut().zip(hi) {
                        let t = *a; *a = SCALE.multiply(add_mod(t,*b));
                        *b = SCALE_ZETA.multiply(canonical(*b-t));
                    }
                }
                pub(crate) fn pointwise(&self,rhs:&Self) -> Self {
                    Self(core::array::from_fn(|i| mul_mod(self.0[i],rhs.0[i])))
                }
                pub(crate) fn add_pointwise(&mut self,a:&Self,b:&Self) {
                    for (dst,(&a,&b)) in self.0.iter_mut().zip(a.0.iter().zip(&b.0)) {
                        *dst=add_mod(*dst,mul_mod(a,b));
                    }
                }
                pub(crate) fn add(&mut self,rhs:&Self) {
                    for (out,&x) in self.0.iter_mut().zip(&rhs.0) { *out=add_mod(*out,x); }
                }
        """):
            raise ValueError("Changed ML polynomial transform")
        return widths, block

    (forward, inverse), block = check(poly, algorithm)
    if claims is not None:
        for name in re.findall(r"\bfn (\w+)", block):
            if name in ("ntt_layer", "intt_layer", "ntt", "intt", "add_pointwise"):
                theorem = name + "_eq" if name in ("ntt", "intt") else name
                claims.append(("ml-dsa/src/native/polynomial.rs", name, "Dsa.Native.MlTransform." + theorem))
        claims.append(("ml-dsa/src/native/algorithm.rs", "row_product", "Dsa.Native.MlTransform.row_product"))
    for before, after in (("ZETAS[start + i]", "ZETAS[start + i + 1]"),
                          ("ZETAS[end - i]", "ZETAS[end + i]"),
                          ("SCALE.multiply(add_mod(t, *b))", "add_mod(t, *b)"),
                          ("SCALE_ZETA.multiply", "SCALE.multiply"),
                          ("result.add_pointwise(a, b)", "result.add(a)")):
        try:
            check(poly.replace(before, after), algorithm.replace(before, after))
        except ValueError:
            continue
        raise ValueError("Accepted changed ML transform: " + after)
    return f"def rustForward : List Nat := {forward}\ndef rustInverse : List Nat := {inverse}"


def bindings(mir, src, claims=None):
    mir = mir.replace("\\", "/")
    crate = src / "lib.rs"
    if " ".join(crate.read_text(encoding="utf-8").split()) != (
            '#![no_std] #![forbid(unsafe_code)] #![doc = include_str!("../README.md")] '
            "mod native; pub use native::{ Error, MlDsa44, MlDsa65, MlDsaParams, Signature, "
            "SigningKey, VerifyingKey, rand_core, };"):
        raise ValueError("Changed ML-DSA API exposure")
    check_verifier((src / "native/algorithm.rs").read_text(encoding="utf-8"), claims)
    params = dispatch(mir, (src / "native/mod.rs").read_text(encoding="utf-8"))
    keys(mir)
    signing(mir)
    native(mir)
    signing_loop(mir)
    expansion(mir)
    return """module
public import Dsa.Ml
public import Dsa.Native.Parameters
public import Dsa.Native.MlHints
public import Dsa.Native.MlWire
@[expose] public section
namespace Dsa.Ml.Wrapper
open LeanCrypto Dsa.Native

""" + params + "\n\n" + transform_schedule(src, claims) + """

def shape : Nat → Nat × Nat
""" + packing(mir) + """
  | _ => (0, 0)

def packWord (w : Nat) : List Nat → Nat → BitVec 128 → BitVec 128
  | [], _, v => v
  | x :: xs, i, v => packWord w xs (i+1) (v ||| (BitVec.ofNat 128 x <<< (i*w)))

def unpackWord (w : Nat) (v : BitVec 128) : Nat → Nat → List Nat
  | 0, _ => []
  | n+1, i =>
    let x := (v >>> (i*w)) &&& ((1#128 <<< w) - 1#128)
    (x.truncate 32).toInt.toNat :: unpackWord w v n (i+1)

def packChunks (w c b : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs =>
    let v := packWord w (xs.take c) 0 0
    (MlWire.digits 8 16 v.toNat).take b ++ packChunks w c b n (xs.drop c)

def unpackChunks (w c b : Nat) : Nat → List Nat → List Nat
  | 0, _ => []
  | n+1, xs =>
    let v := BitVec.ofNat 128 (MlWire.value 8 (xs.take b))
    unpackWord w v c 0 ++ unpackChunks w c b n (xs.drop b)

def pack (w : Nat) (xs : List Nat) :=
  let (c,b) := shape w
  packChunks w c b (32*w / b) xs

def unpack (w : Nat) (xs : List Nat) :=
  let (c,b) := shape w
  unpackChunks w c b (xs.length / b) xs

def seedInput (q : MlParams) (seed : Field 32) := seed.toList ++ [q.k.toUInt8, q.ell.toUInt8]

def splitSeed (bytes : Field 128) :=
  let rest := bytes.toList.drop 32
  (bytes.toList.take 32, rest.take 64, rest.drop 64)

def high (x : Nat) := (((BitVec.ofNat 32 x + (1#32 <<< 12)) - 1#32).sshiftRight 13).toNat
def scaled (x : Nat) := (BitVec.ofNat 32 x <<< 13).toNat

def encodedRows (rows : List (List Nat)) := rows.flatMap fun xs => pack 10 (xs.map high)

def scaledRows (ntt : List Nat → List Nat) (rows : List (List Nat)) :=
  rows.map fun xs => ntt (xs.map (fun x => scaled (high x)))

def readRows (ntt : List Nat → List Nat) : Nat → List Nat → List (List Nat)
  | 0, _ => []
  | k+1, bs => ntt ((unpack 10 (bs.take 320)).map scaled) :: readRows ntt k (bs.drop 320)

def encodePublic {M H : Type} (matrix : List Nat → M) (xof : List Nat → H)
    (ntt : List Nat → List Nat) (rho : List Nat) (rows : List (List Nat)) :=
  let encoded := rho ++ encodedRows rows
  (encoded, matrix rho, scaledRows ntt rows, xof encoded)

def decodePublic {M H : Type} (matrix : List Nat → M) (xof : List Nat → H)
    (ntt : List Nat → List Nat) (k : Nat) (encoded : List Nat) :=
  (matrix (encoded.take 32), readRows ntt k (encoded.drop 32), xof encoded)

def responseWidth (q : MlParams) := 256 * (q.gammaBits + 1) / 8

def expected (q : MlParams) :=
  q.challengeBytes + q.ell * responseWidth q + q.omega + q.k

def hints (q : MlParams) (raw : Bytes) :=
  let tail := raw.drop (q.challengeBytes + q.ell * responseWidth q)
  (tail.take q.omega, tail.drop q.omega)

def response (q : MlParams) (raw : Bytes) (i : Nat) :=
  let bytes := (raw.drop (q.challengeBytes + i * responseWidth q)).take (responseWidth q)
  let words := unpack (q.gammaBits + 1) (bytes.map UInt8.toNat)
  words.map fun (w : Nat) => ((2^q.gammaBits : Nat) : Int) - w

def admissible (q : MlParams) (raw : Bytes) : Bool :=
  let (positions,counts) := hints q raw
  (MlHints.parseRows positions 0 counts).isSome &&
    (List.range q.ell).all fun i =>
      decide ((response q raw i).foldl (fun acc z => max acc z.natAbs) 0 < 2^q.gammaBits - q.beta)

def attempts (ell : Nat) := (65535 + 1 - ell) / ell + 1

def preimage (tr : Field 64) (msg ctx : Bytes) (len : UInt8) :=
  tr.toList ++ [0, len] ++ ctx ++ msg

def maskInput (key random : Field 32) (mu : Field 64) := key.toList ++ random.toList ++ mu.toList

def rejectNorm (x bound : Nat) := decide (x ≥ bound)
def rejectWeight (x bound : Nat) := decide (x > bound)

def accumulate (bad : Bool) (xs : List Int) (limit : Nat) :=
  xs.foldl (fun flag x => flag || rejectNorm x.natAbs limit) bad

def rejectTrial (q : MlParams) (z low delta : List Int) (weight : Nat) :=
  let invalid := accumulate false z (2^q.gammaBits - q.beta)
  let invalid := accumulate invalid low (q.gamma2 - q.beta)
  if invalid then true else accumulate invalid delta q.gamma2 || rejectWeight weight q.omega

def signLoop (reject : Nat → Bool) (emit : Nat → Bytes) (out : Bytes) :
    List Nat → Except Unit Unit × Bytes
  | [] => (.error (), out)
  | i :: rest => if reject i then signLoop reject emit out rest else (.ok (), emit i)

variable {pk sig : Nat} (p : Params pk sig)
abbrev Public := Field pk × p.Key
abbrev Prepared := p.Secret × Public p
abbrev Write := Except p.Error Unit × Bytes
abbrev NativeSign := p.Secret → p.Key → Bytes → Bytes → Field 32 → Bytes → Write p

def fromSeed (expand : Field 32 → Prepared p) (seed : Field 32) := expand seed
def borrowed (sk : Prepared p) := sk.2
def cloned (sk : Prepared p) : Public p := (sk.2.1, sk.2.2)
def asRef (vk : Public p) := vk.1

def tryFrom (raw : Bytes) : Except p.Error (Public p) :=
  match parse pk raw with
  | none => .error p.badLength
  | some encoded => .ok (encoded, p.decode encoded)

def deterministic (sign : NativeSign p) (sk : Prepared p) (msg ctx out : Bytes) : Write p :=
  if ctx.length > 255 then (.error p.badContext, out)
  else if out.length ≠ sig then (.error p.badLength, out)
  else sign sk.1 sk.2.2 msg ctx (Vector.replicate 32 0) out

/-- The trace counts requested RNG bytes, also on a failed fill. -/
def randomized (sign : NativeSign p) (sk : Prepared p) (msg ctx : Bytes)
    (fill : Option (Field 32)) (failed : p.Error) (out : Bytes) : Nat × Write p :=
  if ctx.length > 255 then (0, .error p.badContext, out)
  else if out.length ≠ sig then (0, .error p.badLength, out)
  else match fill with
    | none => (32, .error failed, out)
    | some r => (32, sign sk.1 sk.2.2 msg ctx r out)

def owned (write : Bytes → Write p) : Except p.Error Bytes :=
  let (status, out) := write (List.replicate sig 0)
  match status with
  | .ok _ => .ok out
  | .error e => .error e

def verify (q : MlParams) (tail : p.Key → Bytes → Bytes → Bytes → Bool)
    (vk : Public p) (msg ctx raw : Bytes) :=
  if ctx.length < 256 then
    if raw.length ≠ expected q then false else admissible q raw && tail vk.2 msg ctx raw
  else false

end Dsa.Ml.Wrapper
"""


def checked_wrapper(mir, src, claims=None):
    result = bindings(mir, src, claims)
    # Mutate the compiler output, independently of the source-manifest pins.
    for checker, before, after in (
        (packing, "pack::group::<10, 4, 5, impl FnMut(usize) ->", "pack::group::<10, 4, 6, impl FnMut(usize) ->"),
        (packing, "::to_le_bytes(move _35)", "::to_be_bytes(move _35)"),
        (packing, "_12 = BitOr(copy _12,", "_12 = BitAnd(copy _12,"),
        (packing, "_33 = BitAnd(move _34,", "_33 = BitOr(move _34,"),
        (packing, "AddWithOverflow(copy _29, copy _25)", "SubWithOverflow(copy _29, copy _25)"),
        (expansion, "_64 = slice::<impl [u8]>::copy_from_slice(copy _65, copy _15)",
         "_64 = slice::<impl [u8]>::copy_from_slice(copy _65, copy _16)"),
        (expansion, "_105 = Poly::ntt(move _106)", "_105 = Poly::intt(move _106)"),
        (expansion, "_106 = &mut (*_61)[_82]", "_106 = &mut (*_61)[0 of 1]"),
        (expansion, "_122 = [copy _123]", "_122 = [copy _15]"),
        (expansion, "_100 = pack::<", "_100 = unpack::<"),
        (keys, "Backend>::verify(copy _5, copy _2, copy _3", "Backend>::verify(copy _5, copy _3, copy _2"),
        (signing, "Gt(move _6, const 255_usize)", "Gt(move _6, const 256_usize)"),
        (signing, "_1 = [const 0_u8; 32];", "_1 = [const 1_u8; 32];"),
        (signing, "switchInt(move _20) -> [0: bb12, 1: bb13, otherwise: bb11]",
         "switchInt(move _20) -> [0: bb13, 1: bb12, otherwise: bb11]"),
        (native, "Ne(move _20, move _21)", "Eq(move _20, move _21)"),
        (native, "_0 = Lt(move _3, move _7)", "_0 = Le(move _3, move _7)"),
        (native, "_88 = Ge(move _89, move _90)", "_88 = Gt(move _89, move _90)"),
        (native, "step_by(move _57, const L)", "step_by(move _57, const 1_usize)"),
        (signing_loop, "_209 = Ge(move _210, move _212)", "_209 = Gt(move _210, move _212)"),
        (signing_loop, "_3 = copy (_4.0: i32)", "_3 = copy (_4.1: i32)"),
        (signing_loop, "_249 = Ge(move _250, move _253)", "_249 = Gt(move _250, move _253)"),
        (signing_loop, "_307 = Ge(move _308, const GAMMA2)", "_307 = Gt(move _308, const GAMMA2)"),
        (signing_loop, "_326 = Gt(move _327, move _328)", "_326 = Ge(move _327, move _328)"),
        (signing_loop, "_175 = const 0_u32;", "(*_32)[0 of 1] = const 0_u8; _175 = const 0_u32;"),
        (signing_loop, "_24 = [move _25, move _29, move _30]", "_24 = [move _25, move _30, move _29]"),
        (signing_loop, "Poly::sample_mask(copy _3, move _4,", "Poly::sample_mask(copy _3, const 0_u16,"),
        (signing_loop, "(*_360) = move _378 as u8", "(*_360) = const 0_u8"),
    ):
        if before not in mir:
            raise ValueError("Missing ML negative control: " + before)
        try:
            checker(mir.replace(before, after).replace("\\", "/"))
        except ValueError:
            continue
        raise ValueError("Accepted changed ML MIR: " + after)
    return result

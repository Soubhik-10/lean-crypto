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
    code = re.split(r"\nbb\d+ \(cleanup\):", code, 1)[0]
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
    if not seed.startswith(prefix) or not re.search(r"^const D: u32 = const 13_u32;$", mir, re.M):
        raise ValueError("Changed seed expansion or rounding shift")
    # Tie the two ten-bit callbacks to the actual pack/unpack calls.
    for method_name, number, operation, operands in (
            ("from_seed", 2, "pack", "copy _84, const 10_usize, move _101"),
            ("from_bytes", 0, "unpack", "copy _21, const 10_usize, move _23")):
        heading = "fn " + ALGORITHM + method_name
        loc = re.search("^" + heading + rf"::\{{closure#{number}\}}\(_1: &mut (\{{closure@[^}}]+\}})", mir, re.M)
        if not loc or f"= {operation}::<{loc[1]}>({operands})" not in normal(mir, heading + r"\("):
            raise ValueError("Changed public key packing callback")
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
    diagnostic = rhs if op == "Mul" or keep else rhs.replace("copy ", "move ")
    return (f"_{dst} = {op}WithOverflow({lhs}, {rhs}); "
            f'assert(!move (_{dst}.1: bool), "attempt to compute `{{}} {symbol} {{}}`, which would overflow", '
            f"{lhs.replace('copy ', 'move ')}, {diagnostic}) -> [success: bb{bb}];")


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


def bindings(mir, src):
    mir = mir.replace("\\", "/")
    crate = src / "lib.rs"
    if " ".join(crate.read_text(encoding="utf-8").split()) != (
            '#![no_std] #![forbid(unsafe_code)] #![doc = include_str!("../README.md")] '
            "mod native; pub use native::{ Error, MlDsa44, MlDsa65, MlDsaParams, Signature, "
            "SigningKey, VerifyingKey, rand_core, };"):
        raise ValueError("Changed ML-DSA API exposure")
    params = dispatch(mir, (src / "native/mod.rs").read_text(encoding="utf-8"))
    keys(mir)
    signing(mir)
    native(mir)
    expansion(mir)
    return """module
public import Dsa.Ml
public import Dsa.Native.Parameters
public import Dsa.Native.MlHints
public import Dsa.Native.MlWire
@[expose] public section
namespace Dsa.Ml.Wrapper
open LeanCrypto Dsa.Native

""" + params + """

def seedInput (q : MlParams) (seed : Field 32) := seed.toList ++ [q.k.toUInt8, q.ell.toUInt8]

def splitSeed (bytes : Field 128) :=
  let rest := bytes.toList.drop 32
  (bytes.toList.take 32, rest.take 64, rest.drop 64)

def high (x : Nat) := (x + 2^(13-1) - 1) / 2^13
def scaled (x : Nat) := x * 2^13

def responseWidth (q : MlParams) := 256 * (q.gammaBits + 1) / 8

def expected (q : MlParams) :=
  q.challengeBytes + q.ell * responseWidth q + q.omega + q.k

def hints (q : MlParams) (raw : Bytes) :=
  let tail := raw.drop (q.challengeBytes + q.ell * responseWidth q)
  (tail.take q.omega, tail.drop q.omega)

def response (q : MlParams) (raw : Bytes) (i : Nat) :=
  let bytes := (raw.drop (q.challengeBytes + i * responseWidth q)).take (responseWidth q)
  let words := MlWire.digits (q.gammaBits + 1) 256 (MlWire.value 8 (bytes.map UInt8.toNat))
  words.map fun (w : Nat) => ((2^q.gammaBits : Nat) : Int) - w

def admissible (q : MlParams) (raw : Bytes) : Bool :=
  let (positions,counts) := hints q raw
  (MlHints.parseRows positions 0 counts).isSome &&
    (List.range q.ell).all fun i =>
      decide ((response q raw i).foldl (fun acc z => max acc z.natAbs) 0 < 2^q.gammaBits - q.beta)

def attempts (ell : Nat) := (65535 + 1 - ell) / ell + 1

def preimage (tr : Field 64) (msg ctx : Bytes) (len : UInt8) :=
  tr.toList ++ [0, len] ++ ctx ++ msg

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


def checked_wrapper(mir, src):
    result = bindings(mir, src)
    # Mutate the compiler output, independently of the source-manifest pins.
    for checker, before, after in (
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
    ):
        if before not in mir:
            raise ValueError("Missing ML negative control: " + before)
        try:
            checker(mir.replace(before, after).replace("\\", "/"))
        except ValueError:
            continue
        raise ValueError("Accepted changed ML MIR: " + after)
    return result

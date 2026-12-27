"""Trusted Rust 1.97.1 MIR checks for the two narrow ML-DSA multipliers."""

import re
import subprocess

from dsa_native_mir import ML, blocks, body, check, tables

ARM = "thumbv7em-none-eabi"
RV = "riscv32i-unknown-none-elf"


def selection(triple, cfg):
    lines = set(cfg.splitlines())
    arch = {ARM: "arm", RV: "riscv32"}[triple]
    if (f'target_arch="{arch}"' not in lines or 'target_pointer_width="32"' not in lines
            or (triple == RV and 'target_feature="m"' in lines)):
        raise ValueError(f"unexpected target selection for {triple}")


def loop(out, lhs, rhs, first, block):
    """One complete inlined RV32I loop, including both exits and the back edge."""
    i, cond, test, mask, bit, shifted, index, term, value, shift = range(first, first + 10)
    return f"""_{out} = const 0_u32;
_{i} = const 0_i32;
goto -> bb{block};
}}
bb{block}: {{
_{test} = copy _{i};
_{cond} = Lt(move _{test}, const 12_i32);
switchInt(move _{cond}) -> [0: bb{block+2}, otherwise: bb{block+1}];
}}
bb{block+1}: {{
_{index} = copy _{i};
_{shifted} = Shr({lhs}, move _{index});
_{bit} = BitAnd(move _{shifted}, const 1_u32);
_{mask} = Sub(const 0_u32, copy _{bit});
_{shift} = copy _{i};
_{value} = Shl({rhs}, move _{shift});
_{term} = BitAnd(move _{value}, copy _{mask});
_{out} = Add(copy _{out}, move _{term});
_{i} = Add(copy _{i}, const 1_i32);
goto -> bb{block};
}}
bb{block+2}: {{"""


def product(soft):
    code = """_3 = copy _1 as u32 (IntToInt);
_4 = copy _2 as u32 (IntToInt);
_5 = BitAnd(copy _3, const 4095_u32);
_6 = Shr(copy _3, const 12_i32);
_7 = BitAnd(copy _4, const 4095_u32);
_8 = Shr(copy _4, const 12_i32);
_9 = Mul(copy _5, copy _7);
_11 = Mul(copy _5, copy _8);
_12 = Mul(copy _6, copy _7);
_10 = Add(move _11, move _12);
_13 = Mul(copy _6, copy _8);
_16 = copy _9 as u64 (IntToInt);
_18 = copy _10 as u64 (IntToInt);
_17 = Shl(move _18, const 12_i32);
_15 = Add(move _16, move _17);
_20 = copy _13 as u64 (IntToInt);
_19 = Shl(move _20, const 24_i32);
_14 = Add(move _15, move _19);"""
    n = 26
    if soft:
        for j, (out, lhs, rhs) in enumerate([(9, 5, 7), (11, 5, 8), (12, 6, 7), (13, 6, 8)]):
            code = code.replace(f"_{out} = Mul(copy _{lhs}, copy _{rhs});",
                                loop(out, f"copy _{lhs}", f"copy _{rhs}", n, 3*j + 1))
            n += 10
        code = code.replace("copy _9 as", "move _9 as").replace("copy _13 as", "move _13 as")
    for src, dst in [(14, 25), (25, 24), (24, 23)]:
        code += f"""
_{n} = Shr(copy _{src}, const 23_i32);
_{n+2} = BitAnd(copy _{src}, const 8388607_u64);
_{n+3} = Shl(copy _{n}, const 13_i32);
_{n+1} = Add(move _{n+2}, move _{n+3});
_{dst} = Sub(move _{n+1}, copy _{n});"""
        n += 4
    return code + f"""
_22 = move _23 as i32 (IntToInt);
_21 = Sub(move _22, const 8380417_i32);
_{n+1} = Shr(copy _21, const 31_i32);
_{n} = BitAnd(move _{n+1}, const 8380417_i32);
_0 = Add(copy _21, move _{n});"""


def methods(mir, host, soft, mul_name):
    claims = []

    def polynomial(method, witness, prefix=""):
        code = body(mir, "fn " + prefix + method + r"\(")
        name = mul_name if method == "mul_mod" else method
        claims.append(("ml-dsa/src/native/polynomial.rs", name, "Dsa.Native.MlEmbedded." + witness))
        return code

    # Host division and its reciprocal initializer already match ml_operations.
    check(polynomial("multiply_short", "short_value"),
          loop(0, "copy _1", "copy _2", 3, 1) if soft else "_0 = Mul(copy _1, copy _2);")
    check(polynomial("mul_mod", "polynomial_product"), product(soft))
    check(polynomial("multiply", "twiddle", r"polynomial::<impl at [^>]+>::"), """
_3 = copy (_1.0: i32);
_0 = mul_mod(move _3, move _2) -> [return: bb1, unwind unreachable];
}
bb1: {""")
    const = r"div_rem::\{constant#0\}: u32 ="
    # The no-std targets spell the CTFE unwind edge as a separate resume block.
    init = blocks(body(host, const)).replace("unwind continue", "unwind: bb4")
    if blocks(body(mir, const)) != init + "\nbb4 (cleanup): {\nresume;\n}":
        raise ValueError("different division reciprocal")
    div = r"fn div_rem\("
    expected = blocks(body(host, div))
    if soft:
        reciprocal = "const native::polynomial::div_rem::<GAMMA2>::{constant#0}"
        expected = expected.replace(f"_5 = Mul({reciprocal}, copy _6);",
                                    loop(5, reciprocal, "copy _6", 19, 1))
        expected = expected.replace("_9 = Mul(copy _10, copy _11);",
                                    loop(9, "copy _10", "copy _11", 29, 4))
    if blocks(polynomial("div_rem", "division")) != expected:
        raise ValueError("different short division")
    params = mir.replace("unwind: bb2];", "unwind continue];").replace(
        "\n    bb2 (cleanup): {\n        resume;\n    }", "")
    if tables(params, ML, "ml-dsa") != tables(host, ML, "ml-dsa"):
        raise ValueError("different parameter dispatch")
    entry = blocks(body(mir, r"fn decompose\("))
    arg = ("_6 = Add(copy _1, const GAMMA2);\n_5 = Sub(move _6, const 1_i32);\n"
           "_4 = div_rem::<GAMMA2>(move _5)" if soft else
           "_3 = Add(copy _1, const GAMMA2);\n_2 = Sub(move _3, const 1_i32);\n"
           "_13 = Mul(const 2_i32, const GAMMA2);\n_17 = copy _2 as u32 (IntToInt);")
    pointwise = blocks(body(mir, r"fn polynomial::<impl at [^>]+>::pointwise::\{closure#0\}"))
    if not entry.startswith("bb0: {\n" + arg) or "_0 = mul_mod(move _3, move _5)" not in pointwise:
        raise ValueError("different decomposition or polynomial call")
    return claims


def embedded(root, build, host, evidence):
    cfg = subprocess.check_output(["rustc", "+1.97.1", "--print", "cfg"], text=True)
    if 'target_pointer_width="64"' not in cfg.splitlines():
        raise ValueError("expected a 64-bit reference build")
    evidence["ml_targets"] = {"host": cfg.splitlines()}
    # Both embedded targets select the same alternative definition of mul_mod.
    src = (root / "crates/ml-dsa/src/native/polynomial.rs").read_text(encoding="utf-8")
    cfg32, = re.finditer(r'#\[cfg\(not\(target_pointer_width = "64"\)\)\]\s*'
                         r'#\[inline\]\s*const fn mul_mod\b', src)
    ordinal = 1 + len(re.findall(r"\bfn mul_mod\b", src[:cfg32.start()]))
    mul_name = "mul_mod" if ordinal == 1 else f"mul_mod#{ordinal}"
    claims = set()
    for triple in (ARM, RV):
        cfg = subprocess.check_output(["rustc", "+1.97.1", "--target", triple, "--print", "cfg"], text=True)
        selection(triple, cfg)
        evidence["ml_targets"][triple] = cfg.splitlines()
        path = build / f"{triple}.mir"
        subprocess.run(["cargo", "+1.97.1", "rustc", "--release", "--locked", "--lib",
                        "-p", "lean-ml-dsa", "--target", triple, "--", f"--emit=mir={path}"],
                       cwd=root, check=True)
        mir = path.read_text(encoding="utf-8")
        claims.update(methods(mir, host, triple == RV, mul_name))
        if triple == ARM:
            thumb = cfg
    for name, test in [
        ("missing high product", lambda: methods(mir.replace("_14 = Add(move _15, move _19);",
                                                             "_14 = move _15;"), host, True, mul_name)),
        ("short software loop", lambda: methods(mir.replace("Lt(move _5, const 12_i32)",
                                                           "Lt(move _5, const 11_i32)"), host, True, mul_name)),
        ("mislabeled target", lambda: selection(RV, thumb)),
    ]:
        try:
            test()
        except ValueError:
            evidence["rejected"].append(name)
        else:
            raise ValueError(f"accepted {name}")
    return claims

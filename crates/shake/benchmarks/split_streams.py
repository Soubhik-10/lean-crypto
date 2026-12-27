"""Replay the Windows x64 experiment in SPLIT.md from the workspace root."""

import csv
import ctypes
import json
import os
from pathlib import Path
import statistics
import struct
import subprocess
import sys


OUT = Path("target/shake270")
TARGET = "x86_64-pc-windows-msvc"
VARIANTS = ["baseline", "update", "read", "both"]
SOURCE = Path("crates/shake/src/lib.rs")
PROBE = Path("benchmarks/evm2/dsa/signing_stack.rs").read_text()


def split_loop(source, read):
    """Replace only the inner loop, retaining the block and permutation boundaries."""
    if read:
        start = source.index("            let mut offset", source.index("fn read("))
        end = source.index("            output = rest;", start)
        suffix = "_mut"
        byte = "*b = (self.state[self.pos / 8] >> (8 * (self.pos % 8))) as u8;"
        word = "w.copy_from_slice(&self.state[self.pos / 8].to_le_bytes());"
    else:
        start = source.index("            let mut offset")
        end = source.index("            if self.pos == RATE", start)
        suffix = ""
        byte = "self.state[self.pos / 8] ^= u64::from(*b) << (8 * (self.pos % 8));"
        word = "self.state[self.pos / 8] ^= u64::from_le_bytes(*w);"
    if "self.pos.is_multiple_of(8)" not in source[start:end]:
        raise ValueError("unexpected scalar loop")
    return source[:start] + f"""
            let n = (self.pos.wrapping_neg() & 7).min(block.len());
            let (head, body) = block.split_at{suffix}(n);
            for b in head {{
                {byte}
                self.pos += 1;
            }}
            let (words, tail) = body.as_chunks{suffix}::<8>();
            for w in words {{
                {word}
                self.pos += 8;
            }}
            for b in tail {{
                {byte}
                self.pos += 1;
            }}
""" + source[end:]


# Keep the existing benchmark's stream function and cases in the stack probe.
# Instrument the library containing the concrete calls, never the hook itself.
CALLS = """
use lean_ml_dsa::{MlDsa44, SigningKey};
pub fn sign(key: &SigningKey<MlDsa44>, msg: &[u8], out: &mut [u8]) -> bool {
    key.sign_with_context_into(msg, &[], out).is_ok()
}
pub fn xof(rate: usize, data: &[u8], out: &mut [u8], chunk: usize) -> bool {
    match rate {
        168 => stream::<Shake<168>>(data, out, chunk),
        136 => stream::<Shake<136>>(data, out, chunk),
        _ => unreachable!(),
    }
    true
}
"""

DRIVER = """
use lean_ml_dsa::{MlDsa44, SigningKey};
use std::hint::black_box;

fn main() {
    let key = SigningKey::<MlDsa44>::from_seed(&[7; 32]);
    let oracle = independent::SigningKey::<independent::MlDsa44>::from_seed(&[7; 32]);
    let mut output = vec![0; 2420];
    for b in [1, 9, 17] {
        let msg = [b; 32];
        let expected = oracle.sign_with_context(&msg, &[]).unwrap();
        let mut call = || calls::sign(black_box(&key), black_box(&msg), black_box(&mut output));
        #[cfg(signing_peaks)]
        println!("ml44-{b},{}", stack::peak(&mut call));
        #[cfg(not(signing_peaks))]
        {
            assert!(call());
            let mut times = [0; 7];
            for sample in &mut times {
                let start = std::time::Instant::now();
                for _ in 0..32 { assert!(call()); }
                *sample = start.elapsed().as_nanos() / 32;
            }
            times.sort_unstable();
            println!("ml44-{b},32,2420,0,0,{},{},{}", times[0], times[3], times[6]);
        }
        assert_eq!(output.as_slice(), expected.as_slice());
    }
    #[cfg(signing_peaks)]
    for RATE in [168usize, 136] {
        let data = [0xab; 4096];
        let mut out = [0; 4096];
        for (n, m, chunk) in CASES {
            let peak = stack::peak(|| calls::xof(RATE, &data[..n], &mut out[..m], chunk));
            black_box(&out[..m]);
            println!("shared-{RATE}-split,{n},{m},97,{chunk},{peak}");
        }
    }
}
"""


def build(bench, peaks):
    compiler = "nightly" if peaks else "1.97.1"
    rustc = subprocess.check_output(["rustup", "which", "--toolchain", compiler, "rustc"],
                                    text=True).strip()
    flags = ["-Ctarget-feature=+sse2"] + (["-Zinstrument-mcount"] if peaks else [])
    out = OUT / ("peaks" if peaks else "timing")
    command = ["cargo", "+1.97.1", "build", "--release", "--locked", "--lib", "--target", TARGET,
               "--target-dir", out, "-p", "lean-shake", "-p", "lean-ml-dsa",
               "--features", "shared-shake", "--message-format=json"]
    if not peaks:
        command.extend(["--test", "shake"])
    report = subprocess.check_output(command, env=dict(os.environ, RUSTC=rustc,
                                     RUSTFLAGS=" ".join(flags)), text=True)
    deps = {row["target"]["name"]: row["filenames"][0] for line in report.splitlines()
            if (row := json.loads(line))["reason"] == "compiler-artifact"
            and row["filenames"][0].endswith(".rlib")}

    def compile_rs(src, output, externs, *extra, driver=False):
        opts = flags[:1] if driver else flags
        args = [rustc, "--edition=2024", "-Copt-level=3", "-Ccodegen-units=1",
                "-L", f"dependency={out}/{TARGET}/release/deps",
                "-L", f"dependency={output.parent}", *extra, *opts]
        for name in externs.split():
            args.extend(["--extern", f"{name}={deps[name]}"])
        if output.suffix == ".rlib":
            args.extend(["--crate-type=rlib", "--crate-name", output.stem[3:]])
            deps[output.stem[3:]] = output
        subprocess.run([*args, src, "-o", output], check=True)

    ml = Path("crates/ml-dsa/src/lib.rs")
    externs = "hybrid_array shake signature zeroize lean_keccak_lanes"
    compile_rs(ml, out / "libindependent.rlib", externs)
    for variant in VARIANTS:
        folder = out / variant
        folder.mkdir(exist_ok=True)
        source = SOURCE.read_text()
        if variant in ("update", "both"):
            source = split_loop(source, False)
        if variant in ("read", "both"):
            source = split_loop(source, True)
        (folder / "lib.rs").write_text(source)
        (folder / "scalar.rs").write_bytes(SOURCE.with_name("scalar.rs").read_bytes())
        compile_rs(folder / "lib.rs", folder / "liblean_shake.rlib", "digest zeroize")
        compile_rs(ml, folder / "liblean_ml_dsa.rlib", externs + " lean_shake",
                   "--cfg", 'feature="shared-shake"')
        if not peaks:
            compile_rs("crates/shake/tests/shake.rs", folder / "tests.exe",
                       "lean_shake shake sha3 hex_literal", "--test")
            subprocess.run([folder / "tests.exe"], check=True)
            compile_rs(bench, folder / "shake.exe", "lean_shake shake")
        compile_rs(OUT / "calls.rs", folder / "libcalls.rlib", "lean_ml_dsa lean_shake")
        cfg = ["--cfg", "signing_peaks"] if peaks else []
        compile_rs(OUT / "driver.rs", folder / "driver.exe", "lean_ml_dsa independent calls",
                   *cfg, driver=True)


def prepare(revision):
    OUT.mkdir(parents=True, exist_ok=True)
    spec = f"{revision}:crates/shake/benches/shake.rs"
    blob = subprocess.check_output(["git", "rev-parse", "--verify", "--end-of-options", spec],
                                   text=True).strip()
    if blob != "5667e0cd348c7409b0ce1d98cf63b4e5c40c242e":
        raise ValueError("use the corrected benchmark revision listed in SPLIT.md")
    text = subprocess.check_output(["git", "show", blob], text=True)
    bench = OUT / "shake.rs"
    bench.write_text(text)
    stream = text[text.index("fn stream"):text.index("fn sample")]
    cases = "[" + text.split("read_chunk) in [", 1)[1].split("] {", 1)[0] + "]"
    imports = "use lean_shake::{ExtendableOutput, Shake, Update, XofReader};\n"
    (OUT / "calls.rs").write_text(imports + stream + CALLS)
    stack = PROBE[PROBE.index("#[cfg(signing_peaks)]\nmod stack"):PROBE.index("fn main()")]
    stack = stack[:stack.rindex("#[cfg")]
    (OUT / "driver.rs").write_text(stack + DRIVER.replace("CASES", cases).replace("RATE", "rate"))
    build(bench, False)
    build(bench, True)


def image_size(path):
    """PE file size and .text virtual size, excluding PDBs."""
    data = path.read_bytes()
    pe, = struct.unpack_from("<I", data, 0x3C)
    sections, = struct.unpack_from("<H", data, pe + 6)
    optional, = struct.unpack_from("<H", data, pe + 20)
    for i in range(sections):
        pos = pe + 24 + optional + 40 * i
        if data[pos:pos + 8].rstrip(b"\0") == b".text":
            return len(data), struct.unpack_from("<I", data, pos + 8)[0]
    raise ValueError(f"no PE text section in {path}")


def measure(cpu):
    kernel = ctypes.windll.kernel32
    if not 0 <= cpu < 64:
        raise ValueError("expected a Windows x64 logical processor in 0..63")
    if not kernel.SetProcessAffinityMask(ctypes.c_void_p(-1), ctypes.c_size_t(1 << cpu)):
        raise ctypes.WinError()
    samples = {}
    peaks = {}
    for variant in VARIANTS:
        output = subprocess.check_output([OUT / "peaks" / variant / "driver.exe"], text=True)
        for line in output.splitlines():
            key, peak = line.rsplit(",", 1)
            peaks[variant, key] = int(peak)
    # Balanced order. Each variant occupies each position once.
    for order in ("0132", "1203", "2310", "3021"):
        for index in order:
            variant = VARIANTS[int(index)]
            root = OUT / "timing" / variant
            for name in ("shake", "driver"):
                output = subprocess.check_output([root / (name + ".exe")], text=True)
                for line in output.splitlines()[int(name == "shake"):]:
                    key, low, mid, high = line.rsplit(",", 3)
                    samples.setdefault((variant, key), []).append((int(low), int(mid), int(high)))

    with (OUT / "split.csv").open("w", newline="") as target:
        rows = csv.writer(target, lineterminator="\n")
        rows.writerow("variant,implementation,input_bytes,output_bytes,update_chunk,read_chunk,"
                      "round1_ns,round2_ns,round3_ns,round4_ns,min_ns,median_ns,max_ns,"
                      "peak_bytes,file_bytes,text_bytes".split(","))
        for (variant, key), runs in samples.items():
            driver = key.startswith("ml44-")
            if len(runs) != 4:
                raise ValueError(f"missing sample for {variant}/{key}")
            low, mid, high = zip(*runs)
            exe = "driver.exe" if driver else "shake.exe"
            probe = key.split(",")[0] if driver else key
            peak = "" if key.startswith("reference") else peaks[variant, probe]
            rows.writerow([variant, *key.split(","), *mid, min(low), statistics.median(mid),
                           max(high), peak, *image_size(OUT / "timing" / variant / exe)])


if __name__ == "__main__":
    if len(sys.argv) != 3 or sys.argv[1] not in ("build", "run"):
        raise SystemExit("use build BENCH_REV or run CPU")
    if sys.argv[1] == "build":
        prepare(sys.argv[2])
    else:
        measure(int(sys.argv[2]))

"""Opt-in matched Windows x64 probes. See v160-dispatch.md."""
import csv
import ctypes
import json
import os
from pathlib import Path
import statistics
import subprocess
import sys

OUT = Path("target/hash238")
HOST = "x86_64-pc-windows-msvc"
READERS = ("sha3", "shared-shake")


def build():
    OUT.mkdir(parents=True, exist_ok=True)
    # Reuse the existing single-thread mcount callback without instrumenting the driver.
    src = Path("benchmarks/evm2/dsa/signing_stack.rs").read_text()
    hook = OUT / "hook.rs"
    hook.write_text(src[src.index("#[cfg(signing_peaks)]\nmod stack"):
                        src.index("#[cfg(any(signing_timings, signing_peaks))]")])
    compiler = subprocess.check_output(
        ["rustup", "which", "--toolchain", "nightly", "rustc"], text=True
    ).strip()
    subprocess.run([compiler, "-vV"], check=True)
    flags = ["-Ctarget-feature=+sse2", "-Ccodegen-units=1"]
    for mode in ("timing", "peaks"):
        root = OUT / mode
        release = root / HOST / "release"
        hooks = ["-Zinstrument-mcount"] if mode == "peaks" else []
        cfg = ["--cfg", "signing_peaks"] if hooks else []
        for reader in READERS:
            env = dict(os.environ, RUSTC=compiler, RUSTFLAGS=" ".join(flags + hooks),
                       STACK_PROBE=str(hook.resolve()))
            env.pop("CARGO_ENCODED_RUSTFLAGS", None)
            features = "fast-keccak" + (",shared-shake" if reader == "shared-shake" else "")
            output = subprocess.check_output(
                ["cargo", "+1.97.1", "build", "--release", "--locked", "--lib", "--target", HOST,
                 "--target-dir", root, "-p", "lean-sphincs", "--features", features,
                 "--message-format=json-render-diagnostics"],
                env=env, text=True,
            )
            active, = (row["features"] for row in map(json.loads, output.splitlines())
                       if row["reason"] == "compiler-artifact" and row["target"]["name"] == "lean_sphincs")
            if "fast-keccak" not in active or "asm-keccak" in active:
                raise ValueError(f"unexpected Keccak configuration: {active}")
            env["READER"] = "shared-shake" if "shared-shake" in active else "sha3"
            deps = release / "deps"
            externs = ["--extern", f"lean_sphincs={release / 'liblean_sphincs.rlib'}"]
            for name in ("alloy_primitives", "cpufeatures"):
                lib, = deps.glob(f"lib{name}-*.rlib")
                externs.extend(["--extern", f"{name}={lib}"])
            subprocess.run(
                [compiler, "--edition=2024", "-Copt-level=3", *flags, *cfg, *externs,
                 "-L", f"dependency={deps}", "-L", f"dependency={root / 'release/deps'}",
                 Path(__file__).with_suffix(".rs"), "-o", root / f"{reader}.exe"],
                env=env, check=True,
            )


def probe(mode, reader):
    exe = OUT / mode / f"{reader}.exe"
    header, *rows = subprocess.check_output([exe], text=True).splitlines()
    print(mode, header)
    if header.split(",")[0] != reader:
        raise ValueError(f"unexpected SHAKE reader: {header}")
    return header, {k: int(v) for k, v in csv.reader(rows)}, exe.stat().st_size


def run():
    if not ctypes.windll.kernel32.SetProcessAffinityMask(ctypes.c_void_p(-1), ctypes.c_size_t(4)):
        raise ctypes.WinError()
    stacks = {reader: probe("peaks", reader) for reader in READERS}
    if len({banner.partition(",")[2] for banner, _, _ in stacks.values()}) != 1:
        raise ValueError("SHAKE variants disagree on dispatch or key size")
    series = {}
    for i in range(8):
        for reader in (READERS if i % 2 == 0 else reversed(READERS)):
            header, times, size = probe("timing", reader)
            expected, peaks, peak_size = stacks[reader]
            if header != expected or times.keys() != peaks.keys():
                raise ValueError(f"unmatched timing {header} vs stack {expected}")
            for operation, ns in times.items():
                key = (*header.split(","), operation, peaks[operation], size, peak_size)
                series.setdefault(key, []).append(ns)
    with (OUT / "matched.csv").open("w", newline="") as output:
        writer = csv.writer(output, lineterminator="\n")
        writer.writerow("reader,short_nodes,message_batch,key_bytes,operation,peak_bytes,"
                        "timing_exe_bytes,peak_exe_bytes,min_ns,median_ns,max_ns".split(","))
        for key, values in series.items():
            writer.writerow([*key, min(values), statistics.median(values), max(values)])


if __name__ == "__main__":
    if sys.argv[1:] == ["build"]:
        build()
    elif sys.argv[1:] == ["run"]:
        run()
    else:
        raise SystemExit("use build or run")

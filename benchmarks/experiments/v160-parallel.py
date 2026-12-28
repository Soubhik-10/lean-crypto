"""Reproduce the isolated Windows 160-v1 benchmark from the workspace root."""

import ctypes
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tempfile

OUT = Path("target/v160-269")
SOURCE = Path("crates/sphincs/src")
PROBE = Path("benchmarks/experiments/v160-parallel.rs")
HOST = "x86_64-pc-windows-msvc"


def build(source, peaks):
    compiler = "nightly" if peaks else "1.97.1"
    root = OUT / ("peaks" if peaks else "timing")
    rustc = subprocess.check_output(
        ["rustup", "which", "--toolchain", compiler, "rustc"], text=True
    ).strip()
    flags = ["-Ctarget-feature=+sse2", "-Ccodegen-units=1"]
    hooks = ["-Zinstrument-mcount"] if peaks else []
    env = dict(os.environ, RUSTC=rustc, RUSTFLAGS=" ".join(flags + hooks))
    subprocess.run(
        ["cargo", "+1.97.1", "build", "--release", "--locked", "--lib", "--target", HOST,
         "--target-dir", root, "-p", "lean-sphincs", "--features", "v160-parallel"],
        check=True, env=env,
    )
    release = root / HOST / "release"
    deps = release / "deps"
    args = [rustc, "--edition=2024", "-Copt-level=3", *flags, "-L", f"dependency={deps}",
            "-L", f"dependency={root / 'release/deps'}"]
    externs = []
    for name in ("alloy_primitives", "sha3", "wide", "rayon_core"):
        lib, = deps.glob(f"lib{name}-*.rlib")
        externs.extend(["--extern", f"{name}={lib}"])
    candidate = root / "libcandidate.rlib"
    subprocess.run(
        [*args, "--crate-name", "candidate", "--crate-type=rlib", "--cfg",
         'feature="v160-parallel"', *hooks, *externs, source / "lib.rs", "-o", candidate],
        check=True,
    )
    # The callback lives in the driver, which must never instrument itself.
    cfg = ["--cfg", "peaks"] if peaks else []
    subprocess.run(
        [*args, *externs[:2], "--extern", f"candidate={candidate}", "--extern",
         f"lean_sphincs={release / 'liblean_sphincs.rlib'}", *cfg, PROBE, "-o", root / "probe.exe"],
        check=True,
    )


def prepare():
    OUT.mkdir(parents=True, exist_ok=True)
    bench = Path("crates/crypto/benches/dsa.rs").read_text(encoding="utf-8")
    allocator = OUT / "allocator.rs"
    allocator.write_text(bench[bench.index("struct CountingAllocator;"):bench.index("struct Input {")])
    os.environ["COUNTING_ALLOCATOR"] = str(allocator.resolve())
    with tempfile.TemporaryDirectory(dir=OUT) as tmp:
        source = Path(tmp).resolve().relative_to(Path.cwd())
        shutil.copytree(SOURCE, source / SOURCE)
        subprocess.run(["git", "apply", f"--directory={source.as_posix()}",
                        PROBE.with_suffix(".patch")], check=True)
        build(source / SOURCE, False)
        build(source / SOURCE, True)
    subprocess.run([OUT / "timing/probe.exe", "validate"], check=True)
    with (OUT / "peaks.csv").open("wb") as data:
        subprocess.run([OUT / "peaks/probe.exe"], check=True, stdout=data)


if __name__ == "__main__":
    if sys.argv[1:] == ["build"]:
        prepare()
    elif sys.argv[1:] == ["run"]:
        if not ctypes.windll.kernel32.SetProcessAffinityMask(ctypes.c_void_p(-1), ctypes.c_size_t(0x55)):
            raise ctypes.WinError()
        with (OUT / "timing.csv").open("wb") as data:
            subprocess.run([OUT / "timing/probe.exe"], check=True, stdout=data)
    else:
        raise SystemExit("use build or run")

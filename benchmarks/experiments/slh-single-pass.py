"""Build the single-pass SLH-DSA experiment in target/, leaving crate sources intact."""

import os
from pathlib import Path
import shutil
import subprocess

HERE = Path(__file__).resolve().parent
os.chdir(HERE.parents[1])
OUT = Path("target/slh-setup")
CRATE = Path("crates/slh-dsa")
COPY = OUT / CRATE
HOST = "x86_64-pc-windows-msvc"
CARGO = "+1.97.1"


def run(*cmd, **kwargs):
    subprocess.run(cmd, check=True, **kwargs)


def build(mode, target):
    peaks = mode == "peaks"
    toolchain = "nightly" if peaks else CARGO[1:]
    compiler = subprocess.check_output(
        ["rustup", "which", "--toolchain", toolchain, "rustc"], text=True
    ).strip()
    flags = ["-Zinstrument-mcount"] if peaks else []
    directory = OUT / mode
    features = ["--features", "shared-shake"] if mode == "shared" else []
    run(
        "cargo", CARGO, "build", "--release", "--locked", "-p", "lean-slh-dsa", *features,
        "--target", target, "--target-dir", directory,
        env=dict(os.environ, RUSTC=compiler, RUSTFLAGS=" ".join(flags)),
    )
    deps = directory / target / "release/deps"
    rustc = [compiler, "--edition=2024", "--target", target, "-C", "opt-level=3",
             "-L", f"dependency={deps}"]

    def external(name):
        (rlib,) = deps.glob(f"lib{name}-*.rlib")
        return f"--extern={name}={rlib}"

    names = ["hybrid_array", "shake", "signature", "zeroize"]
    if target == HOST:
        names += ["bytemuck", "lean_keccak_lanes"]
    if mode == "shared":
        names.append("lean_shake")
        flags += ["--cfg", 'feature="shared-shake"']
    lib = directory / "liblean_slh_dsa.rlib"
    run(*rustc, *flags, "--crate-name=lean_slh_dsa", "--crate-type=rlib",
        *map(external, names), COPY / "src/lib.rs", "-o", lib)
    if target != HOST:
        return
    rustc += [f"--extern=lean_slh_dsa={lib}"]
    if peaks:
        run(*rustc, "--cfg", "signing_peaks", OUT / "probe.rs", "-o", OUT / "peaks.exe")
        run(OUT / "peaks.exe")
    else:
        run(*rustc, "--test", external("zeroize"), COPY / "tests/top_tree_cache.rs",
            "-o", OUT / "checks.exe")
        run(OUT / "checks.exe", "--test-threads=1")
        run(*rustc, "--cfg", "timings", OUT / "probe.rs", "-o", OUT / "timings.exe")
        for cfg in ["separate", "combined", "both"]:
            run(*rustc, "--cfg", "code_size", "--cfg", cfg,
                OUT / "probe.rs", "-o", OUT / f"{cfg}.exe")


def main():
    shutil.copytree(CRATE, COPY, dirs_exist_ok=True)
    run("git", "apply", f"--directory={OUT.as_posix()}", HERE / "slh-single-pass.patch")
    # Reuse the unchanged entropy fixture and uninstrumented stack marker.
    test = (CRATE / "tests/top_tree_cache.rs").read_text()
    stack = (HERE.parent / "evm2/dsa/signing_stack.rs").read_text()
    probe = (HERE / "slh-single-pass.rs").read_text()
    with (OUT / "probe.rs").open("w") as f:
        f.write(probe)
        f.write(test[test.index("// Fixed entropy"):test.index("fn compare")])
        start = stack.index("#[cfg(signing_peaks)]\nmod stack")
        f.write(stack[start:stack.index("#[cfg(any(signing_timings, signing_peaks))]", start)])
    build("native", HOST)
    build("embedded", "thumbv7em-none-eabi")
    build("shared", "thumbv7em-none-eabi")
    build("peaks", HOST)


if __name__ == "__main__":
    main()

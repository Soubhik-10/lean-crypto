"""Build the isolated ML-DSA mask experiment and collect raw Windows x64 samples."""
import csv
import json
import os
import shutil
import struct
import subprocess
import sys
from pathlib import Path

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
BUILD = ROOT / "target/ml-mask"
MODES = {"scalar": [], "groups": ["grouped"], "batch": ["batch"], "both": ["batch", "grouped"]}
STACK = ROOT / "benchmarks/evm2/dsa/signing_stack.rs"


def run(*cmd, env=None):
    return subprocess.check_output(cmd, cwd=ROOT, env=env, text=True)


def dependencies(target, dest, tool, flags):
    rustc = run("rustup", "which", "--toolchain", tool, "rustc").strip()
    deps = {}
    for line in run("cargo", "+1.97.1", "build", "--locked", "--release", "-p", "lean-ml-dsa", "--target", target,
                    "--target-dir", dest, "--message-format=json",
                    env=dict(os.environ, RUSTC=rustc, RUSTFLAGS=" ".join(flags))).splitlines():
        item = json.loads(line)
        for f in item.get("filenames", []):
            if f.endswith(".rlib"):
                deps[item["target"]["name"]] = f
    return deps


def build(cpu, peaks):
    target = "x86_64-pc-windows-msvc"
    flags = ["-C", "opt-level=3", "-C", "target-cpu=" + cpu]
    instrument = ["-Zinstrument-mcount"] if peaks else []
    dest = BUILD / cpu / ("stack" if peaks else "timing")
    deps = dependencies(target, dest, "nightly", flags + instrument)
    common = ["rustc", "+nightly", "--edition=2024", *flags, "-L", "dependency=" + str(dest / target / "release/deps")]
    for mode, options in MODES.items():
        src = BUILD / ("candidate" if options else "base")
        args = common + instrument + [src / "src/lib.rs", "--crate-name", "lean_ml_dsa"]
        for cfg in options:
            args += ["--cfg", cfg]
        for dep in ["lean_keccak_lanes", "shake", "signature", "zeroize", "hybrid_array", "bytemuck"]:
            args += ["--extern", dep + "=" + deps[dep]]
        lib = dest / f"lib{mode}.rlib"
        run(*args, "--crate-type=rlib", "-o", lib)
        exe = dest / (mode + ".exe")
        run(*common, BUILD / "driver.rs", "--extern", "lean_ml_dsa=" + str(lib), "-o", exe,
            *(["--cfg", "signing_peaks"] if peaks else []))
        signatures = run(exe, "check")
        if not options:
            reference = signatures
        assert signatures == reference, (cpu, mode)
        if options and not peaks:
            tests = dest / (mode + "-checks.exe")
            run(*args, "--test", "-o", tests)
            checks = run(tests, "masks_match", "exhaustion_preserves_output", "--include-ignored")
            assert "2 passed" in checks, checks
        print(cpu, "stack" if peaks else "sign", mode, flush=True)


def fallback():
    target = "thumbv7em-none-eabi"
    dest = BUILD / "embedded"
    deps = dependencies(target, dest, "1.97.1", [])
    args = ["rustc", "+1.97.1", "--edition=2024", "--crate-type=rlib", "--target", target,
            "-C", "opt-level=3", "-L", "dependency=" + str(dest / target / "release/deps")]
    for dep in ["shake", "signature", "zeroize", "hybrid_array"]:
        args += ["--extern", dep + "=" + deps[dep]]
    for mode in ["batch", "both"]:
        cfg = [arg for name in MODES[mode] for arg in ("--cfg", name)]
        run(*args, *cfg, BUILD / "candidate/src/lib.rs", "-o", dest / f"lib{mode}.rlib")


def prepare():
    src = ROOT / "crates/ml-dsa"
    for name in ("base", "candidate"):
        target = BUILD / name
        shutil.copytree(src / "src", target / "src", dirs_exist_ok=True)
        shutil.copyfile(src / "README.md", target / "README.md")
    candidate = BUILD / "candidate"
    probe = candidate / "probe.rs"
    probe.unlink(missing_ok=True)
    run("git", "apply", "-p3", "--directory=" + candidate.relative_to(ROOT).as_posix(), HERE / "ml-mask.patch")
    stack = STACK.read_text(encoding="utf-8")
    start = stack.index("#[cfg(signing_peaks)]\nmod stack")
    end = stack.index("#[cfg(any(", start)
    (BUILD / "driver.rs").write_text(stack[start:end] + probe.read_text(encoding="utf-8"), encoding="utf-8")


def text_size(path):
    data = path.read_bytes()
    pe, = struct.unpack_from("<I", data, 60)
    n, = struct.unpack_from("<H", data, pe + 6)
    opt, = struct.unpack_from("<H", data, pe + 20)
    for i in range(n):
        offset = pe + 24 + opt + i * 40
        if data[offset:offset+8] == b".text\0\0\0":
            return struct.unpack_from("<I", data, offset + 8)[0]
    raise ValueError("missing PE text")


def decode(cpus):
    with (BUILD / "decode.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["cpu", "bits", "decoder", *[f"ns_{i+1}" for i in range(8)]])
        for cpu in cpus:
            samples = {}
            # Only the unpacker runs here. Both binaries also contain the unused lane helper.
            modes = [("batch", "scalar"), ("both", "grouped")]
            for i in range(8):
                for mode, label in modes:
                    exe = BUILD / cpu / "timing" / (mode + "-checks.exe")
                    record = run(exe, "unpack_timing", "--ignored", "--nocapture")
                    for row in record.splitlines():
                        if "ns/unpack," in row:
                            bits, value = row.split("ns/unpack,")[1].split(",")
                            samples.setdefault((bits, label), []).append(int(value))
                modes.reverse()
            assert len(samples) == 4
            for (bits, mode), values in samples.items():
                assert len(values) == 8
                writer.writerow([cpu, bits, mode, *values])


def measure(cpus):
    with (BUILD / "samples.csv").open("w", newline="", encoding="utf-8") as out:
        writer = csv.writer(out, lineterminator="\n")
        writer.writerow(["cpu", "profile", "message", "attempts", "mode", "stack_bytes", "text_bytes",
                         *[f"ns_{i+1}" for i in range(8)]])
        for cpu in cpus:
            modes = list(MODES)
            samples = {}
            for repeat in range(-1, 8):
                for i in range(4):
                    mode = modes[(i + repeat) % 4]
                    path = BUILD / cpu / ("stack" if repeat < 0 else "timing") / (mode + ".exe")
                    for row in run(path).splitlines():
                        p, msg, value = row.split(",")
                        samples.setdefault((p, msg, mode), []).append(int(value))
            for (profile, msg, mode), (stack, *values) in samples.items():
                attempts = {"44": [4, 1, 19], "65": [1, 3, 14]}[profile][[1, 9, 17].index(int(msg))]
                assert len(values) == 8
                size = text_size(BUILD / cpu / "timing" / (mode + ".exe"))
                writer.writerow([cpu, profile, msg, attempts, mode, stack, size, *values])


if __name__ == "__main__":
    cpus = sys.argv[2:] or ["x86-64"]
    if sys.argv[1] == "build":
        prepare()
        for cpu in cpus:
            for peaks in (False, True):
                build(cpu, peaks)
    elif sys.argv[1] == "fallback":
        prepare()
        fallback()
    elif sys.argv[1] == "measure":
        import ctypes
        if not ctypes.windll.kernel32.SetProcessAffinityMask(ctypes.c_void_p(-1), 4):
            raise ctypes.WinError()
        decode(cpus)
        measure(cpus)
    else:
        raise SystemExit("expected build, fallback or measure")

"""Rebuild the public verification experiment on Windows x64. See README.md."""
import argparse
import csv
import ctypes
import os
from pathlib import Path
import shutil
import struct
import subprocess

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
BUILD = ROOT / "target/ecdsa-tables"
TARGET = "x86_64-pc-windows-msvc"
FEATURES = ["--cfg", 'feature="p384"', "--cfg", 'feature="p521"']
ROUTES = ["wire", "facade", "once", "adapter", "generator", "both"]


def replace(text, old, new):
    if text.count(old) != 1:
        raise ValueError("review changed input: " + old)
    return text.replace(old, new)


def candidate():
    """Keep the public-window scan, scalar operations and projective check verbatim."""
    src = ROOT / "crates/ecdsa"
    dst = BUILD / "candidate"
    shutil.copytree(src / "src", dst / "src", dirs_exist_ok=True)
    shutil.copyfile(src / "README.md", dst / "README.md")
    point = dst / "src/point.rs"
    code = replace(point.read_text(), "    fn odd_multiples(", "    pub(crate) fn odd_multiples(")
    start = code.index("    pub(crate) fn mul_add_public(")
    end = code.index("        let mut pending", start)
    code = code[:start] + """    pub(crate) fn mul_add_public(
        a: Uint<N>, b: Uint<N>, curve: &Curve<N>, tables: [&[Self; 8]; 2],
    ) -> Self {
""" + code[end:]
    point.write_text(code)

    api = dst / "src/api.rs"
    code = api.read_text()
    start = code.index("pub(crate) fn verify_digest<")
    end = code.index("\n}", start) + 2
    verify = replace(code[start:end], "point: &Point<N>,", "tables: [&[Point<N>; 8]; 2],")
    verify = replace(verify, "curve\n        .generator()\n        .mul_add_public(u, point, v, curve)",
                     "Point::mul_add_public(u, v, curve, tables)")
    # Keep the ordinary path too, so the only change in that path is where tables are made.
    code = code[:start] + verify + code[end:]
    code = replace(code, "api::verify_digest(&CURVE, &self.point, digest, r, s)", """api::verify_digest(
            &CURVE, [&Multiples::generator().0, &Multiples::of(self).0], digest, r, s)""")
    anchor = "        impl signature::hazmat::PrehashVerifier<Signature>"
    code = replace(code, anchor, """
        pub struct Multiples([crate::point::Point<$limbs>; 8]);

        impl Multiples {
            pub fn generator() -> Self {
                Self(CURVE.generator().odd_multiples(&CURVE))
            }

            pub fn of(key: &VerifyingKey) -> Self {
                Self(key.point.odd_multiples(&CURVE))
            }

            pub fn verify(&self, q: &Self, digest: &[u8; DIGEST_BYTES], sig: &Signature) -> bool {
                let r = Uint::from_be_bytes(&sig.0[..SECRET_KEY_BYTES]);
                let s = Uint::from_be_bytes(&sig.0[SECRET_KEY_BYTES..]);
                api::verify_digest(&CURVE, [&self.0, &q.0], digest, r, s)
            }
        }

        pub fn order() -> [u8; SECRET_KEY_BYTES] {
            let mut bytes = [0; SECRET_KEY_BYTES];
            CURVE.order.modulus.write_be_bytes(&mut bytes);
            bytes
        }
""" + anchor)
    api.write_text(code)
    return dst / "src/lib.rs"


def compile_probe(peaks):
    tool = "nightly" if peaks else "1.97.1"
    root = BUILD / "instrumented" if peaks else BUILD
    rustc = subprocess.check_output(["rustup", "which", "--toolchain", tool, "rustc"], text=True).strip()
    flags = ["-Zinstrument-mcount"] if peaks else []
    subprocess.run([rustc, "-vV"], check=True)
    subprocess.run(["cargo", "+1.97.1", "build", "--locked", "--profile", "bench-no-lto",
                    "--target", TARGET, "--target-dir", root, "-p", "lean-ecdsa",
                    *(["--lib"] if peaks else ["--bench", "operations"])],
                   cwd=ROOT, env=dict(os.environ, RUSTC=rustc, RUSTFLAGS=" ".join(flags)), check=True)
    deps = root / TARGET / "bench-no-lto/deps"
    libs = {}
    for dependency in ("lean_ecdsa der signature rfc6979 subtle sha2 zeroize" +
                       ("" if peaks else " rand_chacha p384 p521")).split():
        libs[dependency], = deps.glob(f"lib{dependency}-*.rlib")

    def build(name, source, externs, args=(), kind="rlib"):
        output = root / ({"rlib": f"lib{name}.rlib", "bin": name + ".exe", "cdylib": name + ".dll"}[kind])
        command = [rustc, "--edition=2024", "--target", TARGET, "--crate-name", name,
                   "--crate-type", kind, "-Copt-level=3", "-Ccodegen-units=1", "-Clto=off",
                   "-L", f"dependency={deps}", "-L", f"dependency={root}"]
        for dep in externs.split():
            command.extend(["--extern", f"{dep}={libs[dep]}"])
        subprocess.run([*command, *(flags if kind == "rlib" else []), *args, source, "-o", output], check=True)
        libs[name] = output
        return output

    build("measured_ecdsa", candidate(), "der signature rfc6979 subtle sha2 zeroize", FEATURES)
    build("lean_crypto", ROOT / "crates/crypto/src/lib.rs", "lean_ecdsa", FEATURES)
    routes = "lean_crypto measured_ecdsa sha2 signature"
    build("groups", HERE / "groups.rs", routes)
    probe = build("probe", HERE / "probe.rs", routes + " groups" + ("" if peaks else " rand_chacha p384 p521"),
                  ["--cfg", "peaks"] if peaks else [], "bin")
    if not peaks:
        with (BUILD / "size.csv").open("w", newline="") as out:
            rows = csv.writer(out)
            rows.writerow(["curve", "route", "file_bytes", "text_bytes"])
            for curve in ("p384", "p521"):
                for route in ROUTES:
                    dll = build("verify", HERE / "groups.rs", routes,
                                ["--cfg", f'only="{curve}"', "--cfg", f'kind="{route}"'], "cdylib")
                    data = dll.read_bytes()
                    pe, = struct.unpack_from("<I", data, 60)
                    sections, = struct.unpack_from("<H", data, pe + 6)
                    optional, = struct.unpack_from("<H", data, pe + 20)
                    starts = [pe + 24 + optional + 40*i for i in range(sections)]
                    text, = [struct.unpack_from("<I", data, i+8)[0] for i in starts if data[i:i+6] == b".text\0"]
                    rows.writerow([curve, route, len(data), text])
    return probe


def host_cpu():
    idle, kernel, user = (ctypes.c_ulonglong() for _ in range(3))
    if not ctypes.windll.kernel32.GetSystemTimes(
            ctypes.byref(idle), ctypes.byref(kernel), ctypes.byref(user)):
        raise ctypes.WinError()
    return idle.value, kernel.value + user.value


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=["prepare", "measure"])
    parser.add_argument("--cpu", type=int, default=2)
    args = parser.parse_args()
    if args.mode == "prepare":
        probe = compile_probe(False)
        subprocess.run([probe, "validate"], cwd=BUILD, check=True)
        stack = compile_probe(True)
        with (BUILD / "stack.csv").open("w") as output:
            subprocess.run([stack], cwd=BUILD, stdout=output, check=True)
    else:
        # This process and its child only. Never change the host's scheduling settings.
        if not ctypes.windll.kernel32.SetProcessAffinityMask(ctypes.c_void_p(-1), ctypes.c_size_t(1 << args.cpu)):
            raise ctypes.WinError()
        idle, total = host_cpu()
        with (BUILD / "samples.csv").open("w") as output:
            subprocess.run([BUILD / "probe.exe", "measure"], cwd=BUILD, stdout=output, check=True)
        after_idle, after_total = host_cpu()
        print(f"Host busy including probe: {1 - (after_idle - idle)/(after_total - total):.1%}")


if __name__ == "__main__":
    main()

#!/usr/bin/env python3
"""Check the native ECDSA SHA-2 translation against the independent Lean reference."""
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time
import tomllib

sys.path.insert(0, str(Path(__file__).resolve().parent))
import check_ecdsa
from check_lean_library import FORMAL, ROOT, audit_controls, check_proof, mutate, record_bindings, reject

PROOFS = FORMAL / "NativeSha2"
NONCE = [FORMAL / "Ecdsa" / f"{name}.lean" for name in ("Montgomery", "Common", "Prehash", "Nonce")]
SRC = ROOT / "crates/ecdsa/src"
MANIFEST = SRC.parent / "Cargo.toml"
# Exact reviewed inputs for the small translator, including cfg selection and callers.
PINS = {
    "sha2": "b80595a88149f44649d0f906def4630083866cba50a55a3503ad17ac790face0",
    "lib": "a240d80f72cc5112efed5d1d7b66463612a4f44dcfdcb6fadaf52729cbd08c4b",
    "api": "f1a4fb34dd128227ec668ec3e8319ebe1987db2f0db833d5588d9902b9c1a428",
    "p384": "4c775141aeaaced76fb7b95808283c29f688a2c2377c90d9b419c5047a7ae64e",
    "p521": "15de31fe9e9ea248f36dec033b0ea4cf93de1eb51922be78187fe56dfd6e1d76",
}


def sha(text):
    return hashlib.sha256(text.encode()).hexdigest()


def one(pattern, text):
    matches = re.findall(pattern, text)
    if len(matches) != 1:
        raise ValueError("expected exactly one Rust expression for " + pattern)
    return matches[0]


def expression(text):
    """Operators in the pinned straight-line u64 expressions, in Rust evaluation order."""
    text = re.sub(r"((?:small|big)[01])\(", r"\1 (", text)
    return (text.replace(".wrapping_add(", " + (").replace(" ^ ", " ^^^ ")
            .replace(" & ", " &&& ").replace("!", "~~~").replace(" >> ", " >>> "))


def check_flow(code, fields, slot, threshold, rhs, t0, t1, assignments):
    """Check the complete control flow represented by the Lean definitions.

    Only the expressions emitted to Lean below can vary in these bodies.
    A pin refresh alone cannot change the order of copies, tests or compressions.
    """
    state = """
        const fn new(words: [u64; 8]) -> Self {
            Self { words, buffer: [0; 128], used: 0, bytes: 0, }
        }
        fn update(&mut self, mut input: &[u8]) {
            self.bytes = self.bytes.wrapping_add(input.len() as u128);
            if self.used != 0 {
                let take = input.len().min(128 - self.used);
                self.buffer[self.used..self.used + take].copy_from_slice(&input[..take]);
                self.used += take;
                input = &input[take..];
                if self.used < 128 { return; }
                compress(&mut self.words, &self.buffer);
                self.used = 0;
            }
            while input.len() >= 128 {
                compress( &mut self.words, input[..128].try_into().expect("block length"), );
                input = &input[128..];
            }
            self.buffer[..input.len()].copy_from_slice(input);
            self.used = input.len();
        }
        fn finish(&mut self, out: &mut [u8]) {
            self.buffer[self.used] = %(marker)s;
            self.buffer[self.used + 1..].fill(0);
            if self.used >= %(cut)s {
                compress(&mut self.words, &self.buffer);
                self.buffer.fill(0);
            }
            self.buffer[%(offset)s..].copy_from_slice(&self.bytes.wrapping_mul(%(factor)s).to_be_bytes());
            compress(&mut self.words, &self.buffer);
            for (chunk, word) in out.as_chunks_mut::<%(storeWidth)s>().0.iter_mut().zip(self.words.iter()) {
                chunk.copy_from_slice(&word.to_be_bytes());
            }
        }
    """ % fields
    actual = one(r"impl State \{ (.*?) \} macro_rules! hash", code)
    if actual != " ".join(state.split()):
        raise ValueError("unexpected State control flow")
    writes = " ".join(f"v[{i}] = {value};" for i, value in assignments)
    compression = f"""
        let mut w = Zeroizing::new([0u64; 16]);
        for (word, bytes) in w.iter_mut().zip(block.as_chunks::<{fields["loadWidth"]}>().0) {{
            *word = u64::from_be_bytes(*bytes);
        }}
        let mut v = Zeroizing::new(*state);
        for (i, k) in K.iter().enumerate() {{
            let j = {slot};
            if i >= {threshold} {{ w[j] = {rhs}; }}
            let t = Zeroizing::new([ {t0}, {t1}, ]);
            {writes}
        }}
        for (word, value) in state.iter_mut().zip(v.iter()) {{
            *word = word.wrapping_add(*value);
        }}
    """
    name, body = one(r"fn (compress)\(state: &mut \[u64; 8\], block: &\[u8; 128\]\) \{ (.*?) \} const fn small0", code)
    if body != " ".join(compression.split()):
        raise ValueError("unexpected compression control flow")
    return [*re.findall(r"\bfn (\w+)", actual), name]


def check_manifest(manifest):
    features = manifest["features"]
    if (manifest["package"]["name"] != "lean-ecdsa" or
            manifest.get("lib", {}).get("path", "src/lib.rs") != "src/lib.rs" or
            features.get("native-sha2") != [] or
            any("dep:sha2" not in features.get(curve, []) for curve in ("p384", "p521"))):
        raise ValueError("review ECDSA library and native-sha2 feature selection")


def translate(src, claims=None):
    code = " ".join(src["sha2"].split("#[cfg(test)]")[0].split())
    methods = {}
    # Check the digest trait and message/prehash routes used at the proof boundary.
    for call in ("fn default() -> Self { Self(State::new($iv)) }",
                 "fn update(&mut self, data: &[u8]) { self.0.update(data); }",
                 "fn finalize_into(mut self, out: &mut Output<Self>) { self.0.finish(out); }"):
        one(re.escape(call), code)
        method, = re.findall(r"\bfn (\w+)", call)
        # The digest trait follows the State implementation in the file.
        methods["update#2" if method == "update" else method] = {
            "default": "start_eq", "update": "updates_valid", "finalize_into": "finish_eq",
        }[method]
    api = " ".join(src["api"].split())
    for call in ("{ self.sign_prehash_with_rng(rng, &<$hash>::digest(message)) }",
                 "{ signature::hazmat::PrehashVerifier::verify_prehash( self, &<$hash>::digest(message), signature, ) }",
                 "{ key.sign_prehash_with_rng(rng, digest) }",
                 "signature::hazmat::PrehashVerifier::verify_prehash(&key, digest, &signature).is_ok()",
                 "let digest = &digest[..digest.len().min(curve.bytes)];",
                 "let shift = (digest.len() * 8).saturating_sub(curve.bits);"):
        one(re.escape(call), api)
    block = one(r"impl OutputSizeUser for \$name \{ type OutputSize = \$size; \} "
                r"impl BlockSizeUser for \$name \{ type BlockSize = U(\d+); \}", code)
    out = ["module", "public import Adapters.Sha2Compression", "@[expose] public section",
           "namespace NativeSha2.Source", "open Adapters.Sha2", f"def blockBytes : Nat := {block}"]
    for curve in ("p384", "p521"):
        caller = src[curve]
        one(r"bytes: SECRET_KEY_BYTES,", caller)
        one(r"crate::api::curve_api!\(\d+, CurveHash,", caller)
        variant = one(r'#\[cfg\(feature = "native-sha2"\)\]\s+use crate::sha2::(Sha\d+) as CurveHash;', caller)
        fallback = one(r'#\[cfg\(not\(feature = "native-sha2"\)\)\]\s+use sha2::(Sha\d+) as CurveHash;', caller)
        if fallback != variant:
            raise ValueError("different native and default digest aliases")
        width, iv = one(re.escape(f'#[cfg(feature = "{curve}")] hash!( {variant}, ') +
                        r"U(\d+), \[ ([^]]+) \] \);", code)
        out.append(f"def {curve}IV : State := #v[{iv}]")
        for field, value in (("Out", width), ("Digest", one(r"DIGEST_BYTES: usize = (\d+);", caller)),
                             ("Bytes", one(r"SECRET_KEY_BYTES: usize = (\d+);", caller)),
                             ("Bits", one(r"bits: (\d+),", caller))):
            out.append(f"def {curve}{field} : Nat := {value}")
    constants = one(r"const K: \[u64; 80\] = \[ ([^]]+), \];", code)
    out.append(f"def k : List UInt64 := [{constants}]")
    for name in ("small0", "small1", "big0", "big1"):
        rhs = one(r"const fn " + name + r"\(x: u64\) -> u64 \{ ([^}]+) \}", code)
        methods[name] = "schedule_eq" if name.startswith("small") else "step_eq"
        rhs = re.sub(r"x\.rotate_right\((\d+)\)", r"(rotr x \1)", rhs)
        out.append(f"def {name} (x : UInt64) := {expression(rhs)}")
    slot = one(r"let j = ([^;]+);", code)
    out.append(f"def slot (i : Nat) := {expression(slot)}")
    threshold, rhs = one(r"if i >= (\d+) \{ w\[j\] = ([^;]+);", code)
    fields = {}
    for field, pattern in (("marker", r"buffer\[self\.used\] = (\w+);"),
                           ("cut", r"if self\.used >= (\d+)"),
                           ("offset", r"buffer\[(\d+)\.\.\]\.copy_from_slice"),
                           ("factor", r"bytes\.wrapping_mul\((\d+)\)"),
                           ("loadWidth", r"block\.as_chunks::<(\d+)>"),
                           ("storeWidth", r"out\.as_chunks_mut::<(\d+)>")):
        ty = "UInt8" if field == "marker" else "Nat"
        fields[field] = one(pattern, code)
        out.append(f"def {field} : {ty} := {fields[field]}")
    t0, t1 = one(r"let t = Zeroizing::new\(\[ ([^,]+), ([^,]+), \]\);", code)
    assignments = re.findall(r"v\[(\d)\] = ([^;]+);", code)
    checked = check_flow(code, fields, slot, threshold, rhs, t0, t1, assignments)
    if claims is not None:
        methods.update(zip(checked, ("start_eq", "update_valid", "finish_eq", "compress_eq"), strict=True))
        claims.update(("ecdsa/src/sha2.rs", name, "NativeSha2." + lemma) for name, lemma in methods.items())
    rhs = re.sub(r"w\[([^]]+)\]", r"w (\1)", rhs)
    out.append(f"def scheduled (w : Nat → UInt64) (i : Nat) :=\n"
               f"  let j := slot i\n  if i ≥ {threshold} then {expression(rhs)} else w j")
    t0 = expression(t0.replace("*k", "key").replace("w[j]", "word"))
    out.append(f"def step (v : State) (key word : UInt64) : State :=\n"
               f"  let t0 := {t0}\n  let t1 := {expression(t1)}")
    # Substitute each assignment in sequence so that a later read sees the latest value.
    v = [f"v[{i}]" for i in range(8)]
    for idx, rhs in assignments:
        rhs = re.sub(r"v\[(\d)\]", lambda m: "(" + v[int(m[1])] + ")", rhs)
        v[int(idx)] = expression(rhs.replace("t[0]", "t0").replace("t[1]", "t1"))
    out.append("  #v[" + ", ".join(v) + "]")
    out.append("def feed (word value : UInt64) := word + value")
    out.append("end NativeSha2.Source")
    return "\n".join(out) + "\n"


def snapshot():
    files = [MANIFEST, Path(__file__).resolve(), ROOT / "scripts/check_lean_library.py",
             FORMAL / "lean-toolchain", FORMAL / "lakefile.toml", FORMAL / "lake-manifest.json",
             FORMAL / "Adapters/Sha2.lean", FORMAL / "Adapters/Sha2Compression.lean",
             FORMAL / "LeanCrypto/Bytes.lean", FORMAL / "LeanCrypto/BigEndian.lean",
             FORMAL / "LeanCrypto/Audit.lean", *sorted(PROOFS.glob("*.lean")),
             *(SRC / (p + ".rs") for p in PINS), ROOT / "Cargo.lock", *NONCE,
             *(SRC / p for p in check_ecdsa.PINS), ROOT / "scripts/check_ecdsa.py",
             ROOT / "scripts/ecdsa_limbs.py", ROOT / "scripts/ecdsa_points.py"]
    return {p.relative_to(ROOT).as_posix(): sha(p.read_text(encoding="utf-8")) for p in files}


def build(src, logs, negative=None):
    generated = logs / "NativeSha2/Source.lean"
    generated.parent.mkdir(parents=True)
    generated.write_text(translate(src), encoding="utf-8")
    check_proof(generated, generated.read_bytes())
    env = os.environ.copy()
    env["LEAN_PATH"] = os.pathsep.join([str(logs), str(FORMAL / ".lake/build/lib/lean")])
    rust = logs / "Ecdsa/Rust.lean"
    modules = [generated, PROOFS / "Compression.lean", PROOFS / "Streaming.lean"]
    if not negative:
        # Rebuild the ECDSA gate's pinned source bindings in this evidence tree.
        rust.parent.mkdir()
        rust.write_text(check_ecdsa.translate(check_ecdsa.checked_sources()), encoding="utf-8")
        check_proof(rust, rust.read_bytes())
        modules.extend([rust, *NONCE, PROOFS / "Hmac.lean"])
    for path in modules:
        if negative and path.stem == negative[0]:
            reject(path, negative[1], logs / "rejected.log", FORMAL, env)
            return
        base = logs if path in (generated, rust) else FORMAL
        output = logs / path.parent.name / path.with_suffix(".olean").name
        subprocess.run(["lean", "-DwarningAsError=true", "-R", str(base), "-o", str(output), str(path)],
                       cwd=FORMAL, env=env, check=True)
    if negative:
        raise RuntimeError("negative control did not reach " + negative[0])
    return env


def main():
    before = snapshot()
    check_manifest(tomllib.loads(MANIFEST.read_text(encoding="utf-8")))
    src = {p: (SRC / (p + ".rs")).read_text(encoding="utf-8") for p in PINS}
    for name, digest in PINS.items():
        if sha(src[name]) != digest:
            raise RuntimeError(f"review the SHA-2 translation before changing the {name}.rs pin")
    for name in before:
        if name.endswith(".lean"):
            check_proof(name, (ROOT / name).read_bytes())
    version = subprocess.check_output(["lean", "--version"], cwd=FORMAL, text=True).strip()
    pin = (FORMAL / "lean-toolchain").read_text().strip().split(":v")[1]
    if not version.startswith(f"Lean (version {pin},"):
        raise RuntimeError("Lean version differs from lean-toolchain")
    subprocess.run(["lake", "build", "LeanCrypto.Audit", "LeanCrypto.BigEndian", "Adapters.Sha2Compression"],
                   cwd=FORMAL, check=True)
    logs = FORMAL / ".cache/library-evidence/native-sha2" / str(time.time_ns())
    env = build(src, logs)
    audit = PROOFS / "Audit.lean"
    subprocess.run(["lean", "-DwarningAsError=true", "--run", str(audit)],
                   cwd=FORMAL, env=env, check=True)
    audit_controls(audit.read_text(encoding="utf-8"), "NativeSha2", logs, FORMAL, env)
    # Bypass the source pins. First exercise the branch checker, then require
    # proof failures on successfully translated expressions.
    branches = [
        ("refill branch", "sha2", "if self.used < 128", "if self.used <= 128", "unexpected State control flow"),
        ("alias", "p384", "crate::sha2::Sha384", "crate::sha2::Sha512", "different native and default digest aliases"),
    ]
    for name, source, old, new, expected in branches:
        try:
            translate({**src, source: mutate(src[source], old, new)})
        except ValueError as error:
            if str(error) != expected:
                raise
        else:
            raise RuntimeError("accepted changed " + name)
    controls = [
        ("block", "type BlockSize = U128", "type BlockSize = U64", "Streaming", "Source.blockBytes = 128"),
        ("constant", "0x428a2f98d728ae22", "0x428a2f98d728ae23", "Compression", "Source.k = constants"),
        ("round", "x.rotate_right(28)", "x.rotate_right(29)", "Compression", "Source.step v key word"),
        ("padding", "self.used >= 112", "self.used >= 111", "Streaming", "omega could not prove the goal"),
        ("width", "U48,", "U49,", "Streaming", "outBytes Variant.sha384"),
    ]
    for name, old, new, module, error in controls:
        modified = {**src, "sha2": mutate(src["sha2"], old, new)}
        build(modified, logs / name, (module, error))
    # SimpleHmac and the DRBG live outside this crate. Mutate their native
    # instantiation, leaving the independently checked nonce equations intact.
    model = (PROOFS / "Hmac.lean").read_text(encoding="utf-8")
    hmac = [
        ("split", "hash v (inner :: parts)]\n", "hash v (inner :: parts.drop 1)]\n", "List.drop 1 parts"),
        ("lastV", "a.length), b)", "a.length), b.take 2)", "List.take 2"),
    ]
    for name, old, new, expected in hmac:
        path = logs / (name + ".lean")
        path.write_text(mutate(model, old, new), encoding="utf-8")
        reject(path, expected, path.with_suffix(".log"), FORMAL, env)
    if before != snapshot():
        raise RuntimeError("SHA-2 inputs changed during checking")
    claims = set()
    evidence = {"scope": "ECDSA native-sha2, byte-aligned inputs with bit length below 2^128",
                "lean": version, "python": sys.version, "inputs": before,
                "translation": sha(translate(src, claims)),
                "rejected": ["missing contract", "injected assumption",
                             *(c[0] for c in branches + controls + hmac)]}
    record_bindings("NativeSha2", claims)
    (logs / "evidence.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(logs / "evidence.json")


if __name__ == "__main__":
    main()

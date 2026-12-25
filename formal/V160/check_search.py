#!/usr/bin/env python3
"""Check a narrow source contract for v160 SSE2/AVX2 search, after the scalar proof.

Run with the scalar checker's evidence.json as the argument and its LEAN_PATH.
The recognized loops use the native widths without fast-keccak. The SIMD
permutation, per-lane hash agreement and other x86 kernels are outside this gate.
"""
import importlib.util
import json
import os
from pathlib import Path
import re
import sys

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
SRC = ROOT / "crates/sphincs/src"
spec = importlib.util.spec_from_file_location("scalar", ROOT / "scripts/check_sphincs_v160.py")
scalar = importlib.util.module_from_spec(spec)
spec.loader.exec_module(scalar)


def recognize(sources):
    """Require the complete loops including cfg guards, early returns and scalar tails."""
    def require(file, fragment):
        if " ".join(sources[file].split()).count(" ".join(fragment.split())) != 1:
            raise ValueError("changed x86 search in " + file)

    def fields(file, pattern):
        found, = re.findall(pattern, sources[file], re.M)
        return tuple(map(int, found))

    sse2, avx2 = fields("hash/batch.rs", r'#\[cfg\(not\(target_feature = "avx2"\)\)\]\s+'
                        r'pub\(crate\) const WIDTH: usize = (\d+);\s+'
                        r'#\[cfg\(target_feature = "avx2"\)\]\s+pub\(crate\) const WIDTH: usize = (\d+);')
    target, low, mid, kept = fields("v160/params.rs", r"const TARGET_SUM: u16 = (\d+);\s+"
                                  r"pub\(crate\) const LAYER_HEIGHTS: \[u32; 3\] = \[(\d+), (\d+), 20\];\s+"
                                  r"pub\(crate\) const KEPT_HEIGHT: usize = (\d+);")
    require("v160/params.rs", "pub(crate) const NODE_BYTES: usize = 20;")
    require("hash.rs", """
        #[cfg(all(
            target_arch = "x86_64",
            target_feature = "sse2",
            not(feature = "fast-keccak")
        ))]
        #[path = "hash/batch.rs"]
        mod batch;
    """)
    require("hash.rs", """
        #[cfg(all(target_arch = "x86_64", target_feature = "sse2"))]
        pub(crate) use batch::WIDTH as VERIFY_BATCH_WIDTH;
    """)
    require("hash.rs", '#[cfg(not(feature = "fast-keccak"))] pub(crate) const WIDTH: usize = batch::WIDTH;')
    require("hash.rs", """
        #[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
        pub(crate) mod search {
            use super::{batch::Word, *};
            impl HashContext {
    """)
    require("hash.rs", """
        pub(crate) fn encode_batch(
            &self, message: &Node, first: u32,
        ) -> [Node; VERIFY_BATCH_WIDTH] {
            let mut frame = [0; NODE_INPUT_BYTES + 4];
            frame[..PREFIX_BYTES].copy_from_slice(&self.0[..PREFIX_BYTES]);
            frame[PREFIX_BYTES..NODE_INPUT_BYTES].copy_from_slice(message.as_slice());
            batch::hash(core::array::from_fn(|i| {
                frame[NODE_INPUT_BYTES..]
                    .copy_from_slice(&first.wrapping_add(i as u32).to_be_bytes());
                frame
            }))
        }
    """)
    require("signing.rs", """
        fn find_randomizer(
            public_key: &PublicKey, message: &Message, mut rho: Node, limit: u64,
        ) -> Option<(Node, [u8; super::params::DIGEST_BYTES], u64)> {
            let mut attempt = 0;
            #[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
            if NODE_BYTES == 20 {
                use super::hash::search::{MessageBatch, WIDTH};
                let batch = MessageBatch::new(public_key, message);
                while limit - attempt >= WIDTH as u64 {
                    let candidates = core::array::from_fn(|_| {
                        let current = rho;
                        rho = next_randomizer(rho);
                        current
                    });
                    let digests = batch.digests(candidates);
                    for (candidate, digest) in candidates.into_iter().zip(digests) {
                        let index = digest_index(&digest);
                        if index >> (LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + KEPT_HEIGHT as u32) == 0 {
                            return Some((candidate, digest, index));
                        }
                    }
                    attempt += WIDTH as u64;
                }
            }
            while attempt < limit {
                let digest = message_digest(public_key, message, &rho.0);
                let index = digest_index(&digest);
                if index >> (LAYER_HEIGHTS[0] + LAYER_HEIGHTS[1] + KEPT_HEIGHT as u32) == 0 {
                    return Some((rho, digest, index));
                }
                rho = next_randomizer(rho);
                attempt += 1;
            }
            None
        }
    """)
    require("wots/core.rs", """
        fn find_encoding(
            address: &mut HashContext, message: &Node, counter_limit: u64,
        ) -> Option<(u32, [u8; WOTS_CHAINS])> {
            let mut counter = 0u64;
            #[cfg(all(feature = "v160", target_arch = "x86_64", target_feature = "sse2"))]
            if NODE_BYTES == 20 {
                use super::hash::VERIFY_BATCH_WIDTH as WIDTH;
                while counter_limit - counter >= WIDTH as u64 {
                    let codes = address.encode_batch(message, counter as u32);
                    for code in codes {
                        if let Some(digits) = codeword(&code) {
                            return Some((counter as u32, digits));
                        }
                        counter += 1;
                    }
                }
            }
            while counter < counter_limit {
                if let Some(digits) = codeword(&address.encode(message, &(counter as u32).to_be_bytes())) {
                    return Some((counter as u32, digits));
                }
                counter += 1;
            }
            None
        }
    """)
    return f"""module
@[expose] public section
namespace V160.X86
def sse2 : Nat := {sse2}
def avx2 : Nat := {avx2}
def shift : Nat := {low} + {mid} + {kept}
def target : Nat := {target}
end V160.X86
"""


def main(path):
    run = path.parent
    if path.name != "evidence.json" or run.parent != HERE.parent / ".cache/v160-runs":
        raise ValueError("expected a completed 160-v1 proof run")
    report = json.loads(path.read_text(encoding="utf-8"))
    pins = json.loads((HERE / "upstream.json").read_text(encoding="utf-8"))
    if report["driver_sha256"] != scalar.sha(Path(scalar.__file__).read_bytes()) or (
            report["proof_inputs"]["LeanSphincs/SignPrepared"] != scalar.sha((HERE / "SignPrepared.lean").read_bytes())):
        raise ValueError("stale scalar proof or checker")
    if report["pins"] != pins or "scalar" not in report["backends"] or (
            scalar.translation.extraction.source_snapshot() != pins["rust"]["sources"]):
        raise ValueError("scalar evidence does not match the current source pins")

    sources = {name: (SRC / name).read_text(encoding="utf-8") for name in
               ("hash/batch.rs", "hash.rs", "signing.rs", "wots/core.rs", "v160/params.rs")}
    config = recognize(sources)
    controls = []
    for file, before, after in (
        ("signing.rs", "zip(digests)", "zip(digests.into_iter().rev())"),
        ("wots/core.rs", "counter_limit - counter >=", "counter_limit - counter >"),
        ("hash.rs", "first.wrapping_add", "first.wrapping_sub"),
    ):
        try:
            recognize(sources | {file: sources[file].replace(before, after)})
        except ValueError:
            controls.append(before)
        else:
            raise ValueError("accepted modified search: " + after)

    env = os.environ | {"LEAN_PATH": str(run) + os.pathsep + os.environ["LEAN_PATH"]}
    modules = {
        "V160/X86Config": config.encode(),
        "V160/X86Search": (HERE / "X86Search.lean").read_bytes(),
        "LeanCrypto/Audit": (HERE.parent / "LeanCrypto/Audit.lean").read_bytes(),
        "X86Audit": (HERE / "X86Audit.lean").read_bytes(),
    }
    for name, data in modules.items():
        if re.search(rb"\b(?:sorry|admit|axiom|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b", data):
            raise ValueError("proof escape in " + name)
        (run / (name + ".lean")).write_bytes(data)
        log = scalar.check(run, name, env)
    if "audited x86 search" not in log:
        raise RuntimeError("missing x86 search audit")
    evidence = {
        "scope": "SSE2/AVX2 search without fast-keccak under lane-wise hash agreement, other stages scalar",
        "scalar_evidence": scalar.sha(path.read_bytes()),
        "checker": scalar.sha(Path(__file__).read_bytes()),
        "modules": {k: scalar.sha(v) for k, v in modules.items()},
        "audit": log.strip(), "negative_controls": controls,
    }
    (run / "X86Search.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(log.strip())


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))

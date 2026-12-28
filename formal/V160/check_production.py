#!/usr/bin/env python3
"""Replay the production feature boundaries against a completed scalar and x86 search run."""
import itertools
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tomllib

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[1]
sys.path[:0] = [str(HERE), str(ROOT / "scripts")]
import check_fast_keccak as fast
import check_shake as shake
import check_search as search

scalar = search.scalar
parallel = scalar.parallel
sha = scalar.sha
FEATURES = {
    "fast-keccak": ["dep:cpufeatures"],
    "v160-parallel": ["v160", "dep:rayon-core"],
    "shared-shake": ["dep:lean-shake"],
    "asm-keccak": ["alloy-primitives/asm-keccak"],
}


def recognize(src):
    """The existing checkers handle search exits, fast dispatch and pool forwarding."""
    search.recognize(src)
    parallel.recognize(src)

    def require(name, fragment):
        parallel.once(parallel.compact(src[name]), parallel.compact(fragment))

    require("hash.rs", """
        #[cfg(feature = "shared-shake")]
        use lean_shake::{ExtendableOutput, Shake256, Shake256Reader, Update, XofReader};
        #[cfg(not(feature = "shared-shake"))]
        use sha3::{ Shake256, Shake256Reader, digest::{ExtendableOutput, Update, XofReader}, };
    """)
    require("hash/fast_batch.rs", "pub(super) use fallback::{WIDTH as MESSAGE_WIDTH, Word, permute};")
    require("hash.rs", """
        const PREFIX_BYTES: usize = NODE_BYTES + 22;
        const NODE_INPUT_BYTES: usize = PREFIX_BYTES + NODE_BYTES;
        const PARENT_INPUT_BYTES: usize = PREFIX_BYTES + 2 * NODE_BYTES;
    """)
    require("hash.rs", """
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            addresses[lane].set_position(height, positions[lane]); lane += 1;
        }
    """)
    require("hash.rs", """
        let mut inputs = [[0; NODE_INPUT_BYTES]; VERIFY_BATCH_WIDTH];
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            inputs[lane] = *addresses[lane].node_input(&values[lane].0); lane += 1;
        }
        batch::hash(inputs)
    """)
    require("hash.rs", """
        let mut inputs = [[0; PARENT_INPUT_BYTES]; VERIFY_BATCH_WIDTH];
        let mut lane = 0;
        while lane < VERIFY_BATCH_WIDTH {
            inputs[lane] = *addresses[lane].parent_input(
                &values[lane], &siblings[lane].0, positions[lane] & 1 != 0, );
            lane += 1;
        }
        batch::hash(inputs)
    """)
    require("hash.rs", """
        let mut i = 0;
        while i < N { hasher.update(nodes[i]); i += 1; }
    """)
    require("hash.rs", """
        #[cfg(not(feature = "fast-keccak"))]
        pub(crate) const WIDTH: usize = batch::WIDTH;
        #[cfg(feature = "fast-keccak")]
        pub(crate) const WIDTH: usize = batch::MESSAGE_WIDTH;
        pub(crate) struct MessageBatch([Word; 25]);
        impl MessageBatch {
            pub(crate) fn new(key: &PublicKey, message: &Message) -> Self {
                const RATE: usize = 136;
                const START: usize = 3 * NODE_BYTES + 2 + CONTEXT.len();
                let mut block = [0; RATE];
                block[NODE_BYTES..3 * NODE_BYTES].copy_from_slice(key.as_slice());
                block[3 * NODE_BYTES + 1] = CONTEXT.len() as u8;
                block[3 * NODE_BYTES + 2..START].copy_from_slice(CONTEXT);
                block[START..START + message.len()].copy_from_slice(message.as_slice());
                block[START + message.len()] = 0x01;
                block[RATE - 1] |= 0x80;
                let mut state = [Word::new([0; WIDTH]); 25];
                for (i, word) in block.as_chunks::<8>().0.iter().enumerate() {
                    state[i] = Word::new([u64::from_le_bytes(*word); WIDTH]);
                }
                Self(state)
            }
            pub(crate) fn digests(&self, candidates: [Node; WIDTH]) -> [[u8; DIGEST_BYTES]; WIDTH] {
                let prefixes = candidates.map(|rho| {
                    let mut bytes = [0; NODE_BYTES.next_multiple_of(8)];
                    bytes[..NODE_BYTES].copy_from_slice(rho.as_slice());
                    bytes
                });
                let mut state = self.0;
                for (i, word) in state.iter_mut().enumerate().take(NODE_BYTES.div_ceil(8)) {
                    *word |= Word::new(core::array::from_fn(|lane| {
                        u64::from_le_bytes(prefixes[lane].as_chunks::<8>().0[i])
                    }));
                }
                batch::permute(&mut state);
                core::array::from_fn(|lane| {
                    let mut digest = [0; DIGEST_BYTES];
                    for (bytes, word) in digest.as_chunks_mut::<8>().0.iter_mut().zip(state.iter()) {
                        *bytes = word.to_array()[lane].to_le_bytes();
                    }
                    digest
                })
            }
        }
    """)
    require("wots/core.rs", """
        #[cfg(all(target_feature = "avx2", not(feature = "fast-keccak")))]
        let values = address.chain_ends(chain, values);
        #[cfg(any(not(target_feature = "avx2"), feature = "fast-keccak"))]
        {
            let mut step = 0;
            while step < CHAIN_END {
                let mut lane = 0;
                while lane < WIDTH {
                    addresses[lane].set_position((chain + lane) as u32, u32::from(step));
                    lane += 1;
                }
                values = HashContext::hash_nodes(&mut addresses, values);
                step += 1;
            }
        }
        super::hash::append_nodes(&mut ends, &values);
        chain += WIDTH;
    """)
    require("fors.rs", """
        for group in openings.as_chunks_mut::<WIDTH>().0 {
            let nodes = sign_batch(address, seed, digest, key_pair, tree_index, group);
            super::hash::append_nodes(&mut roots, &nodes);
            tree_index += WIDTH;
        }
    """)
    require("fors.rs", """
        let opening =
            &mut output[tree_index * FORS_OPENING_BYTES..(tree_index + 1) * FORS_OPENING_BYTES];
        opening[..NODE_BYTES].copy_from_slice(secret.as_slice());
        super::signature::write_nodes(&mut opening[NODE_BYTES..], &path);
        roots.update(root);
        tree_index += 1;
    """)
    require("fors.rs", "const FORS_TREE: u32 = 3;")
    require("fors.rs", """
        let bases = core::array::from_fn(|lane| ((first + lane) as u32) << FORS_HEIGHT);
        let targets = core::array::from_fn::<_, WIDTH, _>(|lane| leaf_position(digest, first + lane));
        address.set_domain(FORS_PRF, key_pair);
        let mut readers = bases.map(|base| {
            address.set_position(0, base);
            address.secrets(seed)
        });
        address.set_domain(FORS_TREE, key_pair);
        let mut addresses = core::array::from_fn(|_| address.clone());
        let mut stack = [[Node::ZERO; WIDTH]; FORS_HEIGHT as usize + 1];
        for leaf in 0..1 << FORS_HEIGHT {
            let mut positions = bases.map(|base| base + leaf);
            let values = core::array::from_fn(|lane| {
                let secret = Node::new(readers[lane].take());
                if positions[lane] == targets[lane] {
                    openings[lane][..NODE_BYTES].copy_from_slice(secret.as_slice());
                }
                secret
            });
            HashContext::set_positions(&mut addresses, 0, positions);
            let mut nodes = HashContext::hash_nodes(&mut addresses, values);
            let mut height = 0;
            while height < FORS_HEIGHT && positions[0] & 1 == 1 {
                let left = &stack[height as usize];
                let parents = positions.map(|index| index >> 1);
                for lane in 0..WIDTH {
                    let target = targets[lane] >> height;
                    if parents[lane] == target >> 1 {
                        let sibling = if target & 1 == 0 { nodes[lane] } else { left[lane] };
                        let offset = (height as usize + 1) * NODE_BYTES;
                        openings[lane][offset..offset + NODE_BYTES].copy_from_slice(sibling.as_slice());
                    }
                }
                height += 1;
                HashContext::set_positions(&mut addresses, height, parents);
                nodes = HashContext::hash_parents(&mut addresses, &nodes, *left, positions);
                positions = parents;
            }
            stack[height as usize] = nodes;
        }
        stack[FORS_HEIGHT as usize]
    """)
    require("fors.rs", """
        let nodes = recover_batch(&mut addresses, openings, positions);
        super::hash::append_nodes(roots, &nodes);
        tree_index += VERIFY_BATCH_WIDTH;
    """)


def controls(src):
    rejected = []
    for name, file, before, after in (
        ("swapped lane", "hash.rs", "word.to_array()[lane]", "word.to_array()[lane ^ 1]"),
        ("message width", "hash.rs", "usize = batch::MESSAGE_WIDTH;", "usize = batch::WIDTH;"),
        ("shared word", "hash.rs", "*word |= Word::new", "*word = Word::new"),
        ("reader feature", "hash.rs", '#[cfg(feature = "shared-shake")]',
         '#[cfg(not(feature = "shared-shake"))]'),
        ("reader reset", "fors.rs", "readers[lane].take()", "address.secrets(seed).take()"),
        ("misplaced scalar path", "fors.rs", "&mut opening[NODE_BYTES..]", "&mut opening[..]"),
        ("wrong sibling", "fors.rs", "if target & 1 == 0", "if target & 1 != 0"),
        ("wrong stack slot", "fors.rs", "stack[height as usize] = nodes;",
         "stack[height as usize + 1] = nodes;"),
        ("reversed join", "tree.rs", "let (left, right) = rayon_core::join",
         "let (right, left) = rayon_core::join"),
    ):
        changed = parallel.once(src[file], before).replace(before, after)
        try:
            recognize(src | {file: changed})
        except ValueError:
            rejected.append(name)
        else:
            raise RuntimeError("accepted " + name)
    return rejected


def profile(target, cpu, cfg):
    # These are cfg observations, not builds or additional translation targets.
    arch = target.split("-")[0]
    lanes = "sse2", "avx2", "avx512f", "avx512vl"
    enabled = [f for f in lanes if f'target_feature="{f}"' in cfg]
    if (f'target_arch="{arch}"' not in cfg or
            len(enabled) != {None: 0, "x86-64": 1, "x86-64-v3": 2, "x86-64-v4": 4}[cpu] or
            enabled != list(lanes[:len(enabled)])):
        raise ValueError("stale target configuration")
    return enabled


def inventory():
    manifest = tomllib.loads((ROOT / "crates/sphincs/Cargo.toml").read_text(encoding="utf-8"))
    if manifest["features"] != FEATURES | {"default": [], "v160": []}:
        raise ValueError("unexpected 160-v1 feature wiring")
    cases = []
    for cpu in (None, "x86-64", "x86-64-v3", "x86-64-v4"):
        target = "x86_64-unknown-linux-gnu" if cpu else "aarch64-unknown-linux-gnu"
        flags = ["-C", "target-cpu=" + cpu] if cpu else []
        cfg = subprocess.check_output(["rustc", "--target", target, *flags, "--print", "cfg"], text=True)
        enabled = profile(target, cpu, cfg.splitlines())
        for fast_nodes, pool, shared, asm in itertools.product([False, True], repeat=4):
            selected = [f for f, on in zip(FEATURES, (fast_nodes, pool, shared, asm)) if on]
            portable = 4 if "avx2" in enabled else 2
            if not enabled:
                kernel, nodes, messages = "scalar", 1, 1
            elif not fast_nodes:
                kernel, nodes, messages = "portable", portable, portable
            else:
                kernel = "native portable" if "avx512vl" in enabled else "runtime AVX-512 or portable"
                nodes, messages = 4, portable
            cases.append({
                "target": target, "rustflags": flags, "target_features": enabled,
                "cargo": ["--no-default-features", "--features", ",".join(["v160", *selected])],
                "kernel": kernel, "nodes": nodes, "messages": messages,
                "entry": ["sign", "sign_parallel"] if pool else ["sign"],
                "keccak": "Alloy asm-keccak" if asm else "Alloy",
                "reader": "lean-shake" if shared else "sha3",
            })
    return cases


def main(path):
    run = path.parent
    if path.name != "evidence.json" or run.parent != HERE.parent / ".cache/v160-runs":
        raise ValueError("expected a completed 160-v1 proof run")
    base = json.loads(path.read_bytes())
    x86 = json.loads((run / "X86Search.json").read_bytes())
    src = {p.relative_to(search.SRC).as_posix(): p.read_text(encoding="utf-8")
           for p in search.SRC.rglob("*.rs")}
    recognize(src)
    rejected = controls(src)
    cases = inventory()
    try:
        profile("x86_64-unknown-linux-gnu", "x86-64", [
            'target_arch="x86_64"', 'target_feature="sse2"', 'target_feature="avx2"'])
    except ValueError:
        rejected.append("stale target configuration")
    else:
        raise RuntimeError("accepted stale target configuration")

    search_inputs = {
        "V160/X86Config": search.recognize(src).encode(),
        "V160/X86Search": (HERE / "X86Search.lean").read_bytes(),
        "X86Audit": (HERE / "X86Audit.lean").read_bytes(),
        "LeanCrypto/Audit": (HERE.parent / "LeanCrypto/Audit.lean").read_bytes(),
    }
    if (x86["scalar_evidence"] != sha(path.read_bytes())
            or x86["checker"] != sha(Path(search.__file__).read_bytes())
            or x86["modules"] != {k: sha(v) for k, v in search_inputs.items()}
            or base["driver_sha256"] != sha(Path(scalar.__file__).read_bytes())
            or base["parallel"]["recognizer_sha256"] != sha(Path(parallel.__file__).read_bytes())
            or base["pins"] != json.loads((HERE / "upstream.json").read_bytes())
            or base["pins"]["rust"]["sources"] != scalar.translation.extraction.source_snapshot()
            or "scalar" not in base["backends"]
            or any(base["proof_inputs"]["LeanSphincs/" + name] != sha((HERE / (name + ".lean")).read_bytes())
                   for name in ("Fork", "Parallel", "SignPrepared", "Verifier", "BuildTop"))):
        raise ValueError("stale scalar, parallel or search evidence")

    sources = {name: (ROOT / name).read_text(encoding="utf-8") for name in fast.PINS}
    if {name: fast.sha(s) for name, s in sources.items()} != fast.PINS:
        raise ValueError("changed fast-keccak implementation")
    # Rebuild the shared stream and reader without any library job artifacts.
    reader_sources = shake.snapshot(dsa=False)
    compiler, source, consumers = shake.emit_inputs(run, dsa=False)
    calls = shake.reader_bindings(consumers["sphincs"], shake.call_sources(shake.READER_FILES))
    modules = {
        "LeanCrypto/Hash": (HERE.parent / "LeanCrypto/Hash.lean").read_bytes(),
        "LeanCrypto/Shake": (HERE.parent / "LeanCrypto/Shake.lean").read_bytes(),
        "SharedShake/Rust": shake.bindings(source, calls).encode(),
        "SharedShake/Contracts": (HERE.parent / "SharedShake/Contracts.lean").read_bytes(),
        "SharedShake/Optimized": (HERE.parent / "SharedShake/Optimized.lean").read_bytes(),
        "V160/Reader": (HERE / "Reader.lean").read_bytes(),
        "Batching/Constants": (HERE.parent / "Batching/Constants.lean").read_bytes(),
        "Batching/Bytes": (HERE.parent / "Batching/Bytes.lean").read_bytes(),
        "FastKeccak/Rust": fast.translate(sources).encode(),
        **{"FastKeccak/" + name: (HERE.parent / "FastKeccak" / (name + ".lean")).read_bytes()
           for name in ("Contracts", "Access", "Dispatch")},
        "V160/ProductionLanes": (HERE / "ProductionLanes.lean").read_bytes(),
        "X86Lanes": (HERE / "X86Lanes.lean").read_bytes(),
        "Dsa/Native/SlhTree": (HERE.parent / "Dsa/Native/SlhTree.lean").read_bytes(),
        "V160/ProductionFors": (HERE / "ProductionFors.lean").read_bytes(),
        "V160/Production": (HERE / "Production.lean").read_bytes(),
        "V160/ForsEncoding": (HERE / "ForsEncoding.lean").read_bytes(),
        "ProductionAudit": (HERE / "ProductionAudit.lean").read_bytes(),
    }
    env = os.environ | {"LEAN_PATH": str(run) + os.pathsep + os.environ["LEAN_PATH"]}
    for name, data in modules.items():
        if re.search(rb"\b(?:sorry|sorryAx|admit|axiom|native_decide|implemented_by|ofReduceBool|skipKernelTC)\b", data):
            raise ValueError("proof escape in " + name)
        output = run / (name + ".lean")
        output.parent.mkdir(parents=True, exist_ok=True)
        output.write_bytes(data)
        log = scalar.check(run, name, env)
    if "audited production 160-v1" not in log:
        raise RuntimeError("missing production audit")
    if base["pins"]["rust"]["sources"] != scalar.translation.extraction.source_snapshot():
        raise RuntimeError("160-v1 source changed during proof run")
    if reader_sources != shake.snapshot(dsa=False):
        raise RuntimeError("SHAKE inputs changed during proof run")
    evidence = {
        "scope": "Production lane projections, shared SHAKE256 reader, ordered FORS openings and pool model. External sha3 and scheduler contracts.",
        "scalar": sha(path.read_bytes()), "search": sha((run / "X86Search.json").read_bytes()),
        "rust": base["pins"]["rust"], "fast_keccak": fast.PINS,
        "shared_shake": {"sources": reader_sources, "compiler": compiler, "mir": shake.digest(source),
                         "consumers": {name: shake.digest(text) for name, text in consumers.items()}},
        "rustc": subprocess.check_output(["rustc", "-Vv"], text=True),
        "checker": sha(Path(__file__).read_bytes()), "translator": sha(Path(fast.__file__).read_bytes()),
        "modules": {k: sha(v) for k, v in modules.items()},
        "configurations": cases, "negative_controls": rejected, "audit": log.strip(),
    }
    (run / "Production.json").write_text(json.dumps(evidence, indent=2) + "\n", encoding="utf-8")
    print(log.strip())


if __name__ == "__main__":
    main(Path(sys.argv[1]).resolve(strict=True))

"""Checked specialization of the existing scalar 160-v1 signing translation.

This recognizes one source form. It does not translate general Rust or Rayon.
The model of the fork is in Fork.lean. The surrounding functions and proofs are
replayed from the current Aeneas output and current scalar proof files.
"""
from pathlib import Path
import re
import tomllib

ROOT = Path(__file__).resolve().parents[1]
CRATE = ROOT / "crates/sphincs"
GATE = '#[cfg(feature = "v160-parallel")]'


def once(text, part):
    if text.count(part) != 1:
        raise ValueError(f"expected exactly one occurrence of {part!r}")
    return text


def compact(text):
    # Keep punctuation, identifiers and all operators. No block comments are
    # accepted in the matched regions, including inside a line of code.
    if "/*" in text:
        raise ValueError("unexpected block comment")
    return " ".join(re.sub(r"//[^\n]*", "", text).split())


def recognize(sources):
    tree, signing, entry = (compact(sources[path]) for path in ("tree.rs", "signing.rs", "v160/mod.rs"))
    if sum(s.count("v160-parallel") for s in sources.values()) != 10:
        raise ValueError("unexpected parallel feature gate")
    once(compact(sources["hash.rs"]), compact("""
        #[derive(Clone)]
        #[cfg_attr(all(target_arch = "x86_64", target_feature = "avx2"), repr(align(64)))]
        pub(crate) struct HashContext([u8; PARENT_INPUT_BYTES]);
    """))
    once(entry, '#[path = "../signing.rs"] mod signing; #[path = "../tree.rs"] mod tree;')
    once(entry, GATE + " pub use rayon_core::{ThreadPool, ThreadPoolBuilder};")
    # Check that enabling the feature forwards the very same cached inputs.
    once(entry, compact("""
        #[cfg(feature = "v160-parallel")] impl SigningKey<'_> {
            pub fn sign_parallel( &self, message: &Message, pool: &ThreadPool, )
                -> Result<Signature, SignError> {
                use zeroize::Zeroize;
                let (pk_seed, mut sk_prf) = signing::expand_key(self.seed);
                let initial = signing::randomizer(&sk_prf, &pk_seed, message);
                sk_prf.0.zeroize();
                signing::sign_prepared( self.seed, message, signing::COUNTER_LIMIT,
                    &self.public_key, &self.top, initial,
                    Some(pool), )
            }
        }
    """))
    once(signing, compact("""
        pub fn sign(&self, message: &Message) -> Result<Signature, SignError> {
            let (pk_seed, mut sk_prf) = expand_key(self.seed);
            let initial = randomizer(&sk_prf, &pk_seed, message);
            sk_prf.0.zeroize();
            sign_prepared( self.seed, message, COUNTER_LIMIT, &self.public_key, &self.top,
                initial, #[cfg(feature = "v160-parallel")] None, )
        }
    """))
    once(signing, "initial: Node, " + GATE + " pool: Option<&rayon_core::ThreadPool>, )")
    once(signing, compact("""
        node = build_xmss( &mut address, seed, height, leaf, &mut path[..height as usize],
            #[cfg(feature = "v160-parallel")] pool, );
    """))
    if signing.count(GATE + " None,") != 3 or len(re.findall(r"\bpool\b", signing)) != 2:
        raise ValueError("changed pool forwarding")
    once(tree, compact("""
        pub(crate) fn build_xmss( address: &mut HashContext, seed: &B256, height: u32, target: u32,
            path: &mut [Node], #[cfg(feature = "v160-parallel")] pool: Option<&rayon_core::ThreadPool>, )
            -> Node {
            #[cfg(feature = "v160-parallel")] if let Some(pool) = pool {
                return pool.install(|| fork_xmss(address, seed, (height, 0), target, path));
            }
            build_tree(address, seed, TreeKind::Xmss, height, target, path).0
        }
        #[cfg(feature = "v160-parallel")]
        fn fork_xmss( address: &mut HashContext, seed: &B256, position: (u32, u32), target: u32,
            path: &mut [Node], ) -> Node {
            let (height, index) = position;
            if height <= 3 {
                return build_subtree(address, seed, &mut TreeKind::Xmss, position, target, path).0;
            }
            let child = height - 1;
            let right_target = (target >> child) & 1 != 0;
            let (left_path, right_path) = path.split_at_mut(if right_target { 0 } else { path.len() });
            let mut other = address.clone();
            let (left, right) = rayon_core::join(
                || fork_xmss(address, seed, (child, 2 * index), target, left_path),
                || fork_xmss(&mut other, seed, (child, 2 * index + 1), target, right_path),
            );
            if let Some(sibling) = path.get_mut(child as usize) {
                *sibling = if right_target { left } else { right };
            }
            tree_parent(address, &TreeKind::Xmss, height, index, &left, &right)
        }
    """))


def check_source():
    manifest = tomllib.loads((CRATE / "Cargo.toml").read_text())
    if manifest["features"]["v160-parallel"] != ["v160", "dep:rayon-core"]:
        raise ValueError("unexpected parallel feature dependencies")
    if manifest["dependencies"]["rayon-core"] != {"version": "1.13", "optional": True}:
        raise ValueError("unexpected Rayon dependency")
    src = CRATE / "src"
    sources = {p.relative_to(src).as_posix(): p.read_text(encoding="utf-8") for p in src.rglob("*.rs")}
    recognize(sources)
    # These controls deliberately bypass the source pin.
    controls = [
        ("tree.rs", "height <= 3", "height <= 4"),
        ("tree.rs", "(target >> child) & 1 != 0", "(target >> child) & 1 == 0"),
        ("tree.rs", "if right_target { 0 }", "if !right_target { 0 }"),
        ("tree.rs", "2 * index + 1", "2 * index"),
        ("tree.rs", "let mut other = address.clone()", "let mut other = HashContext::new(&super::PublicKey::ZERO)"),
        ("tree.rs", "{ left } else { right }", "{ right } else { left }"),
        ("tree.rs", "&TreeKind::Xmss, height, index, &left, &right)", "&TreeKind::Xmss, height, index, &right, &left)"),
        ("signing.rs", "                pool,", "                None,"),
        ("v160/mod.rs", "Some(pool)", "None"),
    ]
    for name, before, after in controls:
        changed = once(sources[name], before).replace(before, after)
        try:
            recognize(sources | {name: changed})
        except ValueError:
            continue
        raise RuntimeError(f"accepted changed {name}: {before}")
    return [f"{name}: {before} -> {after}" for name, before, after in controls]


def replay(funs, models):
    """Instantiate the scalar proof at the only changed call in the loop."""
    def block(text, start, end):
        once(text, start)
        return text[text.index(start):text.index(end, text.index(start))]

    rust = "\n".join(block(funs, "def v160.signing." + name + "\n", "\n/--")
                     for name in ("sign_prepared_loop.body", "sign_prepared_loop", "sign_prepared", "SigningKey.sign"))
    call = "v160.tree.build_xmss address2 seed height leaf s4"
    once(rust, call)
    rust = once(rust, "v160.tree.build_xmss").replace("v160.tree.build_xmss", "_root_.V160.Source.fork_xmss")
    proof = "\n".join([
        block(models["LeanSphincs/Exhaustion"].decode(), "theorem counter_exhausted ", "end V160.Source"),
        block(models["LeanSphincs/SignLayer"].decode(), "theorem sign_layer ", "end V160.Source"),
        "attribute [local irreducible] signLayers",
        block(models["LeanSphincs/SignPrepared"].decode(), "theorem sign_prepared ", "/-- One-shot signing"),
    ])
    proof = once(proof, "step with xmss_path").replace("step with xmss_path", "step with fork_xmss_path")
    # The lower branch already proved ht : height.val = 5.
    proof = once(proof, "(by omega) htgt").replace("(by omega) htgt", "ht htgt")
    text = f"""module
public import LeanSphincs.Fork
public import LeanSphincs.SignPrepared
import all LeanSphincs.Exhaustion
import all LeanSphincs.SignLayer
import all LeanSphincs.SignPrepared
import all LeanSphincs.Cache
import all V160.Roundtrip
import Mathlib.Tactic.IntervalCases

@[expose] public section
open Aeneas Aeneas.Std Result
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

noncomputable section
namespace lean_sphincs
open ControlFlow Error
{rust}
end lean_sphincs
end

namespace V160.Source.Parallel
open lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.keygen Spec.randomizer Spec.digest
  Spec.position Spec.forsSign Spec.wotsSign Spec.merkle Spec.wotsPk
local notation "Seed" => Block 32#usize
local notation "Key" => Block 40#usize
local notation "Node" => Block 20#usize
{proof}
end V160.Source.Parallel
"""
    return text.replace("signing.sign_prepared", "signing.parallel_prepared").replace(
        "signing.SigningKey.sign", "signing.SigningKey.sign_parallel").encode()

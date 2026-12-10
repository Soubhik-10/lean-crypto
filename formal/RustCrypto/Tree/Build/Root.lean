module
public import RustCrypto.Tree.Build.Path
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
open lean_sphincs.tree (TreeKind)

/-- Each recursive call computes the requested node of the indexed Merkle tree.
The frame hypothesis carries the public seed, layer and tree across sibling calls. -/
theorem build_subtree_root_spec (value : Nat → Nat → Sphincs.Bytes) (frame : Address → Prop)
    (seed : Aeneas.Std.Array U8 32#usize)
    (hleaf : ∀ (address : Address) (index : U32), index.val < 1024 → frame address →
      lean_sphincs.tree.tree_leaf address seed .Xmss index ⦃ out =>
        nativeNode out.1.1 = value 0 index.val ∧ frame out.2.1 ∧ out.2.2 = .Xmss ⦄)
    (hparent : ∀ (address : Address) (h i : U32) (left right : Node), 0 < h.val → h.val ≤ 10 →
      i.val < 2^(10-h.val) → frame address → nativeNode left = value (h.val-1) (2*i.val) →
      nativeNode right = value (h.val-1) (2*i.val+1) →
      lean_sphincs.tree.tree_parent address .Xmss h i left right ⦃ out =>
        nativeNode out.1 = value h.val i.val ∧ frame out.2 ⦄)
    (n : Nat) (address : Address) (height index target : U32) (path : Slice Node)
    (hvalue : height.val = n) (hh : n ≤ 10) (hi : index.val < 2^(10-n)) (hf : frame address) :
    lean_sphincs.tree.build_subtree address seed .Xmss (height, index) target path ⦃ out =>
      nativeNode out.1.1 = value n index.val ∧ frame out.2.1 ∧ out.2.2.1 = .Xmss ⦄ := by
  apply WP.spec_mono (subtree_path value frame (fun _ => .Xmss) seed hleaf hparent n address
    height index target path hvalue hh hi hf)
  intro out h
  exact ⟨h.1, h.2.1, h.2.2.1⟩

end RustCrypto.BuildRoot

module
public import RustCrypto.Tree.Build.Levels
public import RustCrypto.Tree.Build.Root
public import RustCrypto.Tree.Build.RootCoverage
public import RustCrypto.Tree.Primitives
public import RustCrypto.Wots.PublicLeafBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

/-- The actual Rust tree traversal returns the root of the pinned XMSS tree at every layer. -/
theorem build_xmss_with_path (key : Sphincs.SigningKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Nat)
    (tree : Nat) (height target : U32) (path : Slice Node)
    (hh : height.val ≤ 10) (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      nativeNode out.1 = levelNode
        (treeLevels key layer tree height.val) height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧
      out.2.2.val.map TweakableBridge.nativeNode = patch (fun z => merkleNode
        (Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed layer tree)
        (Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree)
        z (siblingIndex target.val z)) height.val 0 target.val (path.val.map TweakableBridge.nativeNode) ⦄ := by
  let leafVal := Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed layer tree
  let parent := Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree
  let value := merkleNode leafVal parent
  let frame := fun a : Address => a.val.take 27 = treePrefix seed layer tree
  have leaf_ok (a : Address) (i : U32) (hi : i.val < 1024) (hf : frame a) :
      lean_sphincs.tree.tree_leaf a secret .Xmss i ⦃ out =>
        nativeNode out.1.1 = value 0 i.val ∧ frame out.2.1 ∧ out.2.2 = .Xmss ⦄ := by
    have hw : stepWord i.val = i := by
      apply UScalar.eq_of_val_eq
      exact Nat.mod_eq_of_lt (by scalar_tac)
    unfold lean_sphincs.tree.tree_leaf
    have h := public_leaf_statement layer tree i.val a seed secret hf
    rw [hw, hpk, show (native secret).toList = key.seed from hsk] at h
    step with h as ⟨leaf, next, hv, hn⟩
    simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, Aeneas.Std.bind_ok, WP.spec_ok]
    exact ⟨hv, hn.trans hf, trivial⟩
  have parent_ok (a : Address) (h i : U32) (l r : Node) (hpos : 0 < h.val) (_ : h.val ≤ 10)
      (_ : i.val < 2^(10-h.val)) (hf : frame a) (hl : nativeNode l = value (h.val-1) (2*i.val))
      (hr : nativeNode r = value (h.val-1) (2*i.val+1)) :
      lean_sphincs.tree.tree_parent a .Xmss h i l r ⦃ out => nativeNode out.1 = value h.val i.val ∧ frame out.2 ⦄ := by
    apply WP.spec_mono (xmss_parent_statement a seed layer tree h i l r hf)
    intro out hout
    refine ⟨?_, hout.2⟩
    rw [hout.1, hpk, hl, hr]
    have node_rec (k : Nat) (hk : 0 < k) : value k i.val = parent k i.val
        (value (k-1) (2*i.val) ++ value (k-1) (2*i.val+1)) := by
      cases k with
      | zero => omega
      | succ k => rfl
    exact (node_rec h.val hpos).symm
  have hi : (0#u32).val < 2^(10-height.val) := Nat.two_pow_pos _
  unfold lean_sphincs.tree.build_xmss lean_sphincs.tree.build_tree
  simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc]
  step with subtree_path value frame (fun _ => .Xmss) secret leaf_ok parent_ok height.val address height 0#u32 target path rfl hh hi hframe
    as ⟨res, hv, hf, hk, hp⟩
  have ht := tree_levels_root key layer tree height.val
  exact ⟨hv.trans ht.symm, hf, hp⟩

theorem build_xmss_statement (key : Sphincs.SigningKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Nat)
    (tree : Nat) (height target : U32) (path : Slice Node)
    (hh : height.val ≤ 10) (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      nativeNode out.1 = levelNode
        (treeLevels key layer tree height.val) height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ⦄ := by
  apply WP.spec_mono (build_xmss_with_path key address seed secret layer tree height target path hh hpk hsk hframe)
  intro out h
  exact ⟨h.1, h.2.1⟩

/-- For a full-size output path, every written authentication node is the sibling selected
at that level of the pinned XMSS tree. -/
theorem build_xmss_path_statement (key : Sphincs.SigningKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Nat)
    (tree : Nat) (height target : U32) (path : Slice Node)
    (hh : height.val ≤ 10) (ht : target.val < 2^height.val) (hlen : path.val.length = height.val)
    (hpk : nativeNode seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    let levels := treeLevels key layer tree height.val
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      nativeNode out.1 = levelNode levels height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧
      out.2.2.val.map TweakableBridge.nativeNode = List.ofFn (fun l : Fin height.val =>
        levelNode levels l.val (siblingIndex target.val l.val)) ⦄ := by
  dsimp only
  apply WP.spec_mono (build_xmss_with_path key address seed secret layer tree height target path hh hpk hsk hframe)
  intro out ho
  refine ⟨ho.1, ho.2.1, ?_⟩
  rw [ho.2.2, patch_full_path _ _ _ _ ht (by simpa only [List.length_map] using hlen)]
  apply congrArg List.ofFn
  funext l
  exact (tree_levels_at key layer tree height.val l.val (siblingIndex target.val l.val) (by have := l.isLt; omega)
    (sibling_in_range height.val l.val target.val l.isLt ht)).symm

end RustCrypto.BuildRoot

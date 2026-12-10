module
public import RustCrypto.Tree.Build.Root
public import RustCrypto.Tree.Build.RootCoverage
public import RustCrypto.Tree.ParentBridge
public import RustCrypto.Wots.PublicLeafBridge
@[expose] public section
namespace RustCrypto.BuildRoot
open Sphincs
open Sphincs.KeyGenerationAndSigning

def merkleNode (leaf : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest) : Nat → Nat → Digest
  | 0, i => leaf i
  | h+1, i => parent (h+1) i (nodePayload (merkleNode leaf parent h (2*i)) (merkleNode leaf parent h (2*i+1)))

private theorem mapM_id {α β} (xs : List α) (f : α → β) : xs.mapM (m := Id) f = xs.map f :=
  List.idRun_mapM

private theorem row_at (size : Nat) (f : Nat → Digest) (i : Nat) (hi : i < size) :
    ((List.range size).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- Every level of the statement's breadth-first tree contains the corresponding recursive nodes. -/
theorem level_at (leaf : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest)
    (remaining base level index : Nat) (hl : level ≤ remaining) (hi : index < 2^(remaining-level)) :
    let row := (List.range (2^remaining)).map (merkleNode leaf parent base)
    levelNode (merkleLevelsFrom (m := Id) parent base row remaining) level index =
      merkleNode leaf parent (base+level) index := by
  induction remaining generalizing base level with
  | zero =>
    have hz : level = 0 := by omega
    subst level
    change ((List.range (2^0)).map (merkleNode leaf parent base)).getD index 0 = _
    exact row_at _ _ _ hi
  | succ n ih =>
    let row := (List.range (2^(n+1))).map (merkleNode leaf parent base)
    cases level with
    | zero =>
      change row.getD index 0 = _
      exact row_at _ _ _ hi
    | succ level =>
      have hlen : row.length / 2 = 2^n := by simp [row, Nat.pow_succ]
      have habove : (List.range (row.length / 2)).map (fun i => parent (base+1) i
            (nodePayload (row.getD (2*i) 0) (row.getD (2*i+1) 0))) =
          (List.range (2^n)).map (merkleNode leaf parent (base+1)) := by
        rw [hlen]
        apply List.map_congr_left
        intro i hm
        have hib := List.mem_range.mp hm
        dsimp only [row]
        rw [row_at (2^(n+1)) _ (2*i) (by rw [Nat.pow_succ]; omega),
            row_at (2^(n+1)) _ (2*i+1) (by rw [Nat.pow_succ]; omega)]
        rfl
      change levelNode (merkleLevelsFrom (m := Id) parent base row (n+1)) (level+1) index = _
      simp only [merkleLevelsFrom, Bind.bind, Pure.pure, mapM_id, habove, levelNode, List.getD_cons_succ]
      simpa only [levelNode, Nat.add_assoc, Nat.add_comm 1 level] using ih (base+1) level (by omega) (by simpa using hi)

/-- The pinned breadth-first Merkle construction yields the recursive root. -/
theorem level_root (leaf : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest)
    (remaining base : Nat) :
    let row := (List.range (2^remaining)).map (merkleNode leaf parent base)
    levelNode (merkleLevelsFrom (m := Id) parent base row remaining) remaining 0 =
      merkleNode leaf parent (base+remaining) 0 :=
  level_at leaf parent remaining base remaining 0 (by omega) (Nat.two_pow_pos _)


theorem tree_levels_at (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (level index : Nat)
    (hl : level ≤ layerHeight layer) (hi : index < 2^(layerHeight layer-level)) :
    levelNode (treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree) level index =
      merkleNode (fun i => otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (leafOfNat i))
        (fun h i => Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
        level index := by
  unfold treeLevels
  simp only [Bind.bind, mapM_id, merkleLevels]
  simpa only [merkleNode, Nat.zero_add] using level_at
    (fun i => otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (leafOfNat i))
    (fun h i => Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
    (layerHeight layer) 0 level index hl hi


/-- The statement's XMSS root is the recursive hash of its WOTS public leaves. -/
theorem tree_levels_root (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) :
    levelNode (treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree) (layerHeight layer) 0 =
      merkleNode (fun i => otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (leafOfNat i))
        (fun h i => Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
        (layerHeight layer) 0 :=
  tree_levels_at key layer tree _ 0 (by omega) (Nat.two_pow_pos _)

end RustCrypto.BuildRoot

open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib
open Sphincs (Layer TreeIndex TreeLeafIndex)

theorem positioned_xmss_parent (address position : Address) (seed : Node) (layer : Layer) (tree : TreeIndex)
    (height index : U32) (left right : Node) (hframe : address.val.take 27 = treePrefix seed layer tree)
    (hposition : position.val = (positioned (WotsSource.domain address 2#u32 0#u32) height index).val) :
    lean_sphincs.hash.HashContext.hash_parent position left right false ⦃ out =>
      asBits out.1 = Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
        (.node layer tree height.val index.val) (Sphincs.nodePayload (asBits left) (asBits right)) ∧
      out.2.val.take 27 = treePrefix seed layer tree ⦄ := by
  have uh (x : U32) : stepWord x.val = x := by
    cases x
    simp [stepWord, UScalar.val]
  have hpos : position.val.take 40 = typedKeyHead seed layer tree (0 : TreeLeafIndex) .tree height.val index.val := by
    rw [hposition]
    simp [positioned, WotsSource.domain, typedKeyHead, headBytes, List.set_eq_take_append_cons_drop,
      List.setSlice!, List.take_append, List.drop_append, List.take_of_length_le, List.append_assoc,
      hframe, treePrefix, uh]
    have hz : (core.num.U32.to_be_bytes (stepWord 0)).val = [0#u8,0#u8,0#u8,0#u8] := by decide +kernel
    rw [hz]
    exact ⟨by decide +kernel, rfl⟩
  have hbytes := key_head_native seed layer tree (0 : TreeLeafIndex) .tree height.val index.val
  have hseed : HashSig.littleEndianBytes 18 (asBits seed) = (native seed).toList := asBits_bytes seed
  step with TweakableBridge.hash_parent_statement_spec position left right false (asBits seed)
    (Sphincs.keyAddress .tree layer tree 0 height.val index.val) (by rw [hpos, hseed, hbytes])
    as ⟨res, hv, hf⟩
  constructor
  · exact hv
  · have he := congrArg (List.take 27) (hf.trans hpos)
    simpa [List.take_take, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
      List.append_assoc] using he

theorem xmss_parent_statement (address : Address) (seed : Node) (layer : Layer) (tree : TreeIndex)
    (height index : U32) (left right : Node) (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.tree_parent address .Xmss height index left right ⦃ out =>
      asBits out.1 = Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
        (.node layer tree height.val index.val) (Sphincs.nodePayload (asBits left) (asBits right)) ∧
      out.2.val.take 27 = treePrefix seed layer tree ⦄ := by
  unfold lean_sphincs.tree.tree_parent
  simp only [lean_sphincs.tree.HYPERTREE, Aeneas.Std.bind_assoc]
  step with WotsSource.domain_spec as ⟨domain, hd⟩
  step with RustCrypto.set_position_spec as ⟨position, hp⟩
  exact positioned_xmss_parent address position seed layer tree height index left right hframe
    (by simp only [hp, hd, positioned, Aeneas.Std.Array.from_val])

/-- The actual Rust tree traversal returns the root of the pinned XMSS tree at every layer. -/
theorem build_xmss_with_path (key : Sphincs.KeyGenerationAndSigning.ExpandedKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Layer)
    (tree : TreeIndex) (height target : U32) (path : Slice Node)
    (hh : height.val = Sphincs.layerHeight layer) (hpk : asBits seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      asBits out.1 = Sphincs.KeyGenerationAndSigning.levelNode
        (Sphincs.KeyGenerationAndSigning.treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree) height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧
      out.2.2.val.map TweakableBridge.nativeNode = patch (fun z => merkleNode
        (fun i => Sphincs.KeyGenerationAndSigning.otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (Sphincs.leafOfNat i))
        (fun h i => Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
        z (siblingIndex target.val z)) height.val 0 target.val (path.val.map TweakableBridge.nativeNode) ⦄ := by
  let leafVal := fun i => Sphincs.KeyGenerationAndSigning.otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key
    layer tree (Sphincs.leafOfNat i)
  let parent := fun h i => Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i)
  let value := merkleNode leafVal parent
  let frame := fun a : Address => a.val.take 27 = treePrefix seed layer tree
  have leaf_ok (a : Address) (i : U32) (hi : i.val < 1024) (hf : frame a) :
      lean_sphincs.tree.tree_leaf a secret .Xmss i ⦃ out =>
        asBits out.1.1 = value 0 i.val ∧ frame out.2.1 ∧ out.2.2 = .Xmss ⦄ := by
    have hi' : (Sphincs.leafOfNat i.val).val = i.val := Nat.mod_eq_of_lt hi
    have hw : stepWord (Sphincs.leafOfNat i.val).val = i := by
      rw [hi']
      cases i
      simp [stepWord, UScalar.val]
    unfold lean_sphincs.tree.tree_leaf
    have h := public_leaf_statement key layer tree (Sphincs.leafOfNat i.val) a seed secret hpk hsk hf
    rw [hw] at h
    step with h as ⟨leaf, next, hv, hn⟩
    simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, Aeneas.Std.bind_ok, WP.spec_ok]
    exact ⟨hv, hn.trans hf, trivial⟩
  have parent_ok (a : Address) (h i : U32) (l r : Node) (hpos : 0 < h.val) (_ : h.val ≤ 10)
      (_ : i.val < 2^(10-h.val)) (hf : frame a) (hl : asBits l = value (h.val-1) (2*i.val))
      (hr : asBits r = value (h.val-1) (2*i.val+1)) :
      lean_sphincs.tree.tree_parent a .Xmss h i l r ⦃ out => asBits out.1 = value h.val i.val ∧ frame out.2 ⦄ := by
    apply WP.spec_mono (xmss_parent_statement a seed layer tree h i l r hf)
    intro out hout
    refine ⟨?_, hout.2⟩
    rw [hout.1, hpk, hl, hr]
    have node_rec (k : Nat) (hk : 0 < k) : value k i.val = parent k i.val
        (Sphincs.nodePayload (value (k-1) (2*i.val)) (value (k-1) (2*i.val+1))) := by
      cases k with
      | zero => omega
      | succ k => rfl
    exact (node_rec h.val hpos).symm
  have bound : height.val ≤ 10 := by rw [hh]; unfold Sphincs.layerHeight; split <;> decide
  have hi : (0#u32).val < 2^(10-height.val) := Nat.two_pow_pos _
  unfold lean_sphincs.tree.build_xmss lean_sphincs.tree.build_tree
  simp only [Aeneas.Std.uncurry, Aeneas.Std.bind_assoc]
  step with subtree_path value frame (fun _ => .Xmss) secret leaf_ok parent_ok height.val address height 0#u32 target path rfl bound hi hframe
    as ⟨res, hv, hf, hk, hp⟩
  have ht := tree_levels_root key layer tree
  rw [← hh] at ht
  exact ⟨hv.trans ht.symm, hf, hp⟩

theorem build_xmss_statement (key : Sphincs.KeyGenerationAndSigning.ExpandedKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Layer)
    (tree : TreeIndex) (height target : U32) (path : Slice Node)
    (hh : height.val = Sphincs.layerHeight layer) (hpk : asBits seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      asBits out.1 = Sphincs.KeyGenerationAndSigning.levelNode
        (Sphincs.KeyGenerationAndSigning.treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree) height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ⦄ := by
  apply WP.spec_mono (build_xmss_with_path key address seed secret layer tree height target path hh hpk hsk hframe)
  intro out h
  exact ⟨h.1, h.2.1⟩

theorem sibling_in_range (height level target : Nat) (hl : level < height) (ht : target < 2^height) :
    siblingIndex target level < 2^(height-level) := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact ht
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ height-level by omega)
    omega

/-- For a full-size output path, every written authentication node is the sibling selected
at that level of the pinned XMSS tree. -/
theorem build_xmss_path_statement (key : Sphincs.KeyGenerationAndSigning.ExpandedKey)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : Layer)
    (tree : TreeIndex) (height target : U32) (path : Slice Node)
    (hh : height.val = Sphincs.layerHeight layer) (ht : target.val < 2^height.val) (hlen : path.val.length = height.val)
    (hpk : asBits seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    let levels := Sphincs.KeyGenerationAndSigning.treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree
    lean_sphincs.tree.build_xmss address secret height target path ⦃ out =>
      asBits out.1 = Sphincs.KeyGenerationAndSigning.levelNode levels height.val 0 ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧
      out.2.2.val.map TweakableBridge.nativeNode = List.ofFn (fun l : Fin height.val =>
        Sphincs.KeyGenerationAndSigning.levelNode levels l.val (siblingIndex target.val l.val)) ⦄ := by
  dsimp only
  apply WP.spec_mono (build_xmss_with_path key address seed secret layer tree height target path hh hpk hsk hframe)
  intro out ho
  refine ⟨ho.1, ho.2.1, ?_⟩
  rw [ho.2.2, patch_full_path _ _ _ _ ht (by simpa only [List.length_map] using hlen)]
  apply congrArg List.ofFn
  funext l
  exact (tree_levels_at key layer tree l.val (siblingIndex target.val l.val) (by have := l.isLt; omega)
    (by rw [← hh]; exact sibling_in_range height.val l.val target.val l.isLt ht)).symm

end RustCrypto.BuildRoot

module
public import RustCrypto.Tree.ClimbBridge
public import RustCrypto.Verification.Layer.Input
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TreePrimitives
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge
open RustCrypto.Climb RustCrypto.ClimbBridge

def frame (address : Address) (seed : Node) (layer : Fin 3) (tree : Nat) :=
  address.val.take 32 = (typedKeyHead seed layer tree 0 Sphincs.AddressType.tree 0 0).take 32

theorem domain_tree_frame (address : Address) (seed : Node) (layer : Fin 3) (tree : Nat)
    (h : address.val.take 27 = treePrefix seed layer tree) :
    frame (WotsSource.domain address 2#u32 0#u32) seed layer tree := by
  have he := congrArg (List.take 32) (domain_head address 2#u32 0#u32)
  have hz : (core.num.U32.to_be_bytes (stepWord 0)).val = [0#u8,0#u8,0#u8,0#u8] := by decide +kernel
  have htag : stepWord 2 = 2#u32 := rfl
  simpa [frame, List.take_take, h, treePrefix, typedKeyHead, headBytes, List.take_append,
    List.take_of_length_le, List.append_assoc, hz, htag, Sphincs.AddressType.tree] using he

private theorem word_val (x : U32) : stepWord x.val = x := by
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt (by scalar_tac)

theorem position_head (address : Address) (seed : Node) (layer : Fin 3) (tree : Nat)
    (height index : U32) (hf : frame address seed layer tree) :
    (positioned address height index).val.take 40 = typedKeyHead seed layer tree 0 Sphincs.AddressType.tree height.val index.val := by
  unfold frame at hf
  simp only [positioned, Aeneas.Std.Array.from_val]
  rw [hf]
  simp [typedKeyHead, headBytes, word_val, List.take_append, List.take_of_length_le, List.append_assoc]

def sibling (bytes : List U8) (level : Nat) : Sphincs.Bytes :=
  LayerInput.signature ((bytes.drop (18*level)).take 18)

private theorem chunks_path (bytes : List U8) (count : Nat) (hr : 18*count ≤ bytes.length) :
    Sphincs.chunks (LayerInput.signature (bytes.take (18*count))) 18 =
      (List.range count).map (sibling bytes) := by
  simp only [Sphincs.chunks, LayerInput.signature, List.length_map, List.length_take, Nat.min_eq_left hr]
  rw [show (18*count+18-1)/18 = count by omega]
  apply List.map_congr_left
  intro i hi
  have h : i < count := by simpa using hi
  simp only [sibling, LayerInput.signature, ← List.map_drop, ← List.map_take, List.drop_take,
    List.take_take, show min 18 (18*count - 18*i) = 18 by omega]

private theorem recover_fold (bytes : List U8) (seed : Node) (layer : Fin 3) (tree leaf fuel level : Nat)
    (address : Address) (reader : Slice U8) (position : U32) (node : Node)
    (hheight : level+fuel < 4294967296) (hroom : 18*(level+fuel) ≤ bytes.length) (hf : frame address seed layer tree)
    (hr : reader.val = bytes.drop (18*level)) (hp : position.val = leaf / 2^level) :
    let hash := Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer.val tree
    let out := recover fuel level address reader position node
    out.1.map nativeNode = some (foldLevels hash (sibling bytes) leaf level fuel (nativeNode node)) ∧
      frame out.2.1 seed layer tree ∧ out.2.2.val = bytes.drop (18*(level+fuel)) := by
  induction fuel generalizing level address reader position node with
  | zero => exact ⟨rfl,hf,hr⟩
  | succ fuel ih =>
    have hread : 18 ≤ reader.val.length := by rw [hr, List.length_drop]; omega
    let parent := halfPosition position
    let height := stepWord (level+1)
    let current := positioned address height parent
    let next := parentStep current position node (RustParser.readPrefix 18#usize reader hread)
    have hh : height.val = level+1 := step_word_value _ (by omega)
    have hpar : parent.val = leaf / 2^(level+1) := by
      rw [half_position_val, hp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hdir : ((position &&& 1#u32) != 0#u32) = decide (leaf / 2^level % 2 ≠ 0) := by rw [right_position, hp]
    have head := position_head address seed layer tree height parent hf
    have hs := parent_step_native current node (RustParser.readPrefix 18#usize reader hread) position
      (nativeNode seed) (Sphincs.address layer.val tree Sphincs.AddressType.tree 0 height.val parent.val)
      (by rw [show current.val.take 40 = _ from head, key_head_native])
    have hsib : nativeNode (RustParser.readPrefix 18#usize reader hread) = sibling bytes level := by
      simp only [nativeNode, native_list, RustParser.readPrefix, Aeneas.Std.Array.from_val, hr, sibling,
        LayerInput.signature]
      rfl
    have hf' : frame next.2 seed layer tree := by
      have he := congrArg (List.take 32) (hs.2.trans head)
      simpa [frame, List.take_take, typedKeyHead, headBytes, List.take_append, List.take_of_length_le,
        List.append_assoc] using he
    have hr' : (RustParser.readSuffix 18#usize reader).val = bytes.drop (18*(level+1)) := by
      simp only [RustParser.readSuffix, Slice.from_val, hr, List.drop_drop]
      congr 1
    have hw := ih (level+1) next.2 _ parent next.1 (by omega) (by omega) hf' hr' hpar
    simp only [recover, dite_eq_left hread]
    refine ⟨hw.1.trans ?_, hw.2.1, by simpa only [Nat.succ_add, Nat.add_succ] using hw.2.2⟩
    rw [show nativeNode next.1 = _ from hs.1, hh, hpar, hdir, hsib]
    simp only [foldLevels, List.range'_succ, List.map_cons, List.zipIdx_cons, List.foldlM_cons]
    by_cases hz : leaf / 2^level % 2 = 0 <;> simp only [hz, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ite_false, ite_true, not_false_eq_true, decide_true] <;> rfl

theorem frame_prefix (address : Address) (seed : Node) (layer : Fin 3) (tree : Nat)
    (h : frame address seed layer tree) : address.val.take 27 = treePrefix seed layer tree := by
  have he := congrArg (List.take 27) h
  simpa [List.take_take, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
    List.append_assoc] using he

@[step] theorem climb_xmss_statement (address : Address) (reader : Slice U8) (seed node : Node)
    (layer : Fin 3) (tree leaf : Nat) (hf : frame address seed layer tree)
    (hr : 18*Sphincs.layerHeights.getD layer.val 0 ≤ reader.val.length) (hleaf : leaf < 2^32) :
    let height := Sphincs.layerHeights.getD layer.val 0
    lean_sphincs.tree.climb address reader (stepWord leaf) (stepWord height) node ⦃ out =>
      out.1.map nativeNode = some (Sphincs.climb (m := Id)
        (Sphincs.treeNode LeanVM.Semantics.keccakF1600 (nativeNode seed) layer.val tree)
        (nativeNode node) leaf (Sphincs.chunks (LayerInput.signature (reader.val.take (18*height))) 18)) ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧ out.2.2.val = reader.val.drop (18*height) ⦄ := by
  dsimp only
  apply WP.spec_mono (climb_spec _ _ _ _ _)
  rintro _ rfl
  rw [LayerInput.height_word_val, chunks_path _ _ hr, climb_levels]
  have hheight : Sphincs.layerHeights.getD layer.val 0 < 4294967296 := by
    rw [← LayerInput.height_word_val layer]
    exact (stepWord _).bv.isLt
  have h := recover_fold reader.val seed layer tree leaf (Sphincs.layerHeights.getD layer.val 0) 0
    address reader (stepWord leaf) node (by simpa) (by simpa) hf rfl (by simp [step_word_value _ hleaf])
  exact ⟨h.1, frame_prefix _ _ _ _ h.2.1, by simpa using h.2.2⟩

end RustCrypto.TreePrimitives

namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

theorem positioned_xmss_parent (address position : Address) (seed : Node) (layer : Nat) (tree : Nat)
    (height index : U32) (left right : Node) (hframe : address.val.take 27 = treePrefix seed layer tree)
    (hposition : position.val = (positioned (WotsSource.domain address 2#u32 0#u32) height index).val) :
    lean_sphincs.hash.HashContext.hash_parent position left right false ⦃ out =>
      nativeNode out.1 = Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree height.val index.val (nativeNode left ++ nativeNode right) ∧
      out.2.val.take 27 = treePrefix seed layer tree ⦄ := by
  have uh (x : U32) : stepWord x.val = x := by
    cases x
    simp [stepWord, UScalar.val]
  have hpos : position.val.take 40 = typedKeyHead seed layer tree 0 Sphincs.AddressType.tree height.val index.val := by
    rw [hposition]
    simp [positioned, WotsSource.domain, typedKeyHead, headBytes, List.set_eq_take_append_cons_drop,
      List.setSlice!, List.take_append, List.drop_append, List.take_of_length_le, List.append_assoc,
      hframe, treePrefix, uh]
    have hz : (core.num.U32.to_be_bytes (stepWord 0)).val = [0#u8,0#u8,0#u8,0#u8] := by decide +kernel
    rw [hz]
    exact ⟨by decide +kernel, rfl⟩
  have hbytes := key_head_native seed layer tree 0 Sphincs.AddressType.tree height.val index.val
  step with TweakableBridge.hash_parent_statement_spec position left right false (nativeNode seed)
    (Sphincs.address layer tree Sphincs.AddressType.tree 0 height.val index.val) (by rw [hpos, hbytes])
    as ⟨res, hv, hf⟩
  constructor
  · exact hv
  · have he := congrArg (List.take 27) (hf.trans hpos)
    simpa [List.take_take, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
      List.append_assoc] using he

theorem xmss_parent_statement (address : Address) (seed : Node) (layer : Nat) (tree : Nat)
    (height index : U32) (left right : Node) (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.tree.tree_parent address .Xmss height index left right ⦃ out =>
      nativeNode out.1 = Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree height.val index.val (nativeNode left ++ nativeNode right) ∧
      out.2.val.take 27 = treePrefix seed layer tree ⦄ := by
  unfold lean_sphincs.tree.tree_parent
  simp only [lean_sphincs.tree.HYPERTREE, Aeneas.Std.bind_assoc]
  step with WotsSource.domain_spec as ⟨domain, hd⟩
  step with RustCrypto.set_position_spec as ⟨position, hp⟩
  exact positioned_xmss_parent address position seed layer tree height index left right hframe
    (by simp only [hp, hd, positioned, Aeneas.Std.Array.from_val])


end RustCrypto.BuildRoot

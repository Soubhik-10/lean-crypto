module
public import RustCrypto.Tree.ClimbBridge
public import RustCrypto.Verification.Layer.Input
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TreePrimitives
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge
open RustCrypto.Climb RustCrypto.ClimbBridge

def frame (address : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) :=
  address.val.take 32 = (typedKeyHead seed layer tree 0 .tree 0 0).take 32

theorem domain_tree_frame (address : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (h : address.val.take 27 = treePrefix seed layer tree) :
    frame (WotsSource.domain address 2#u32 0#u32) seed layer tree := by
  have he := congrArg (List.take 32) (domain_head address 2#u32 0#u32)
  have hz : (core.num.U32.to_be_bytes (stepWord 0)).val = [0#u8,0#u8,0#u8,0#u8] := by decide +kernel
  have htag : stepWord 2 = 2#u32 := rfl
  simpa [frame, List.take_take, h, treePrefix, typedKeyHead, headBytes, List.take_append,
    List.take_of_length_le, List.append_assoc, hz, htag, Sphincs.AddressType.word] using he

private theorem word_val (x : U32) : stepWord x.val = x := by
  apply UScalar.eq_of_val_eq
  exact Nat.mod_eq_of_lt (by scalar_tac)

private theorem position_head (address : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (height index : U32) (hf : frame address seed layer tree) :
    (positioned address height index).val.take 40 = typedKeyHead seed layer tree 0 .tree height.val index.val := by
  unfold frame at hf
  simp only [positioned, Aeneas.Std.Array.from_val]
  rw [hf]
  simp [typedKeyHead, headBytes, word_val, List.take_append, List.take_of_length_le, List.append_assoc]

def sibling (bytes : List U8) (level : Nat) : Sphincs.Digest :=
  HashSig.ofLittleEndianBytes 18 (((bytes.drop (18*level)).take 18).map (fun b => UInt8.ofBitVec b.bv))

private theorem recover_fold (bytes : List U8) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (start : Sphincs.Digest) (fuel level : Nat)
    (address : Address) (reader : Slice U8) (position : U32) (node : Node)
    (hheight : level+fuel < 4294967296) (hroom : 18*(level+fuel) ≤ bytes.length) (hf : frame address seed layer tree)
    (hr : reader.val = bytes.drop (18*level)) (hp : position.val = leaf.val / 2^level)
    (hn : nativeNode node = Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
      (nativeNode seed) layer tree leaf (sibling bytes) level start) :
    let out := recover fuel level address reader position node
    out.1.map nativeNode = some (Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
      (nativeNode seed) layer tree leaf (sibling bytes) (level+fuel) start) ∧
    frame out.2.1 seed layer tree ∧ out.2.2.val = bytes.drop (18*(level+fuel)) := by
  induction fuel generalizing level address reader position node with
  | zero => exact ⟨congrArg some hn,hf,hr⟩
  | succ fuel ih =>
    have hread : 18 ≤ reader.val.length := by rw [hr, List.length_drop]; omega
    let parent := halfPosition position
    let height := stepWord (level+1)
    let current := positioned address height parent
    let next := parentStep current position node (RustParser.readPrefix 18#usize reader hread)
    have hb : level+1 < 4294967296 := by omega
    have hh : height.val = level+1 := step_word_value _ hb
    have hpar : parent.val = leaf.val / 2^(level+1) := by
      rw [half_position_val, hp, Nat.pow_succ, Nat.div_div_eq_div_mul]
    have hdir : ((position &&& 1#u32) != 0#u32) = leaf.val.testBit level := by
      rw [right_position, hp, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hz : leaf.val / 2^level % 2 = 0
      · simp [hz]
      · simp [show leaf.val / 2^level % 2 = 1 by omega]
    have head := position_head address seed layer tree height parent hf
    have seedBytes : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
    have hs := parent_step_native current node (RustParser.readPrefix 18#usize reader hread) position
      (nativeNode seed) (Sphincs.keyAddress .tree layer tree 0 height.val parent.val)
      (by rw [show current.val.take 40 = _ from head, key_head_native, seedBytes])
    have hnode : nativeNode next.1 = Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) layer tree leaf (sibling bytes) (level+1) start := by
      have hsib : nativeNode (RustParser.readPrefix 18#usize reader hread) = sibling bytes level := by
        simp only [nativeNode, asBits, native_list, RustParser.readPrefix, Aeneas.Std.Array.from_val, hr, sibling]
        rfl
      rw [show nativeNode next.1 = _ from hs.1, hh, hpar, hdir, hsib, hn]
      rfl
    have hf' : frame next.2 seed layer tree := by
      have he := congrArg (List.take 32) (hs.2.trans head)
      simpa [frame, List.take_take, typedKeyHead, headBytes, List.take_append, List.take_of_length_le,
        List.append_assoc] using he
    have hr' : (RustParser.readSuffix 18#usize reader).val = bytes.drop (18*(level+1)) := by
      simp only [RustParser.readSuffix, Slice.from_val, hr, List.drop_drop]
      congr 1
    simpa only [recover, dite_eq_left hread, Nat.succ_add, Nat.add_succ] using
      ih (level+1) next.2 _ parent next.1 (by omega) (by omega) hf' hr' hpar hnode

theorem frame_prefix (address : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (h : frame address seed layer tree) : address.val.take 27 = treePrefix seed layer tree := by
  have he := congrArg (List.take 27) h
  simpa [List.take_take, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
    List.append_assoc] using he

@[step] theorem climb_xmss_statement (address : Address) (reader : Slice U8) (seed node : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hf : frame address seed layer tree) (hr : 18*Sphincs.layerHeight layer ≤ reader.val.length) :
    lean_sphincs.tree.climb address reader (stepWord leaf.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1.map nativeNode = some (Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) layer tree leaf (sibling reader.val) (Sphincs.layerHeight layer) (nativeNode node)) ∧
      out.2.1.val.take 27 = treePrefix seed layer tree ∧ out.2.2.val = reader.val.drop (18*Sphincs.layerHeight layer) ⦄ := by
  apply WP.spec_mono (climb_spec _ _ _ _ _)
  rintro _ rfl
  rw [LayerInput.height_word_val]
  have hlevel : 0+Sphincs.layerHeight layer < 4294967296 := by unfold Sphincs.layerHeight; split <;> decide
  have hleaf : leaf.val < 4294967296 := by have h := leaf.isLt; change leaf.val < 1024 at h; omega
  have h := recover_fold reader.val seed layer tree leaf (nativeNode node) (Sphincs.layerHeight layer)
    0 address reader (stepWord leaf.val) node hlevel (by simpa) hf rfl (by simp [step_word_value _ hleaf]) rfl
  exact ⟨by simpa using h.1, frame_prefix _ _ _ _ h.2.1, by simpa using h.2.2⟩

end RustCrypto.TreePrimitives

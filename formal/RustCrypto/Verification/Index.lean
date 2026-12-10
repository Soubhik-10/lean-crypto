module
public import RustCrypto.Verification.Message.IndexMachine
public import RustCrypto.Serialization.Index
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.AddressBridge

theorem digest_bytes_inverse (d : Aeneas.Std.Array U8 39#usize) : ForsDigest.digestBytes (asBits d) = d := by
  apply Aeneas.Std.Array.ext
  have h : HashSig.littleEndianBytes 39 (asBits d) = (native d).toList := asBits_bytes d
  simp only [ForsDigest.digestBytes, Aeneas.Std.Array.from_val, h, native_list, List.map_map]
  simp only [Function.comp_def, List.map_id']

theorem digest_bottom_tree (d : Sphincs.MessageDigest) :
    (Sphincs.treeOfIndex 0 (Sphincs.digestIndex d)).val = MessageHashBridge.rawTree (ForsDigest.digestBytes d) := by
  change (Sphincs.digestIndex d).val / 256 = _
  rw [MessageHashBridge.digest_index_native]
  have h := MessageHashBridge.raw_leaf_bound (ForsDigest.digestBytes d)
  omega

theorem digest_bottom_leaf (d : Sphincs.MessageDigest) :
    (Sphincs.leafOfIndex 0 (Sphincs.digestIndex d)).val = MessageHashBridge.rawLeaf (ForsDigest.digestBytes d) := by
  change ((Sphincs.digestIndex d).val / 1) % 256 = _
  rw [Nat.div_one,MessageHashBridge.digest_index_native]
  have h := MessageHashBridge.raw_leaf_bound (ForsDigest.digestBytes d)
  omega

theorem read_array_eq {α : Type} [Inhabited α] {n : Usize} (values : Aeneas.Std.Array α n) (index : Usize)
    (hindex : index.val < n.val) : values.index_usize index = .ok (values[index.val]!) := by
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq]
  rw [getElem?_pos values.val index.val (by scalar_tac)]
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos values.val index.val (by scalar_tac)]

theorem bottom_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 0#usize =
    .ok (stepWord (Sphincs.layerHeight 0)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

theorem middle_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 1#usize =
    .ok (stepWord (Sphincs.layerHeight 1)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

theorem top_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 2#usize =
    .ok (stepWord (Sphincs.layerHeight 2)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

end RustCrypto.WholeVerifier

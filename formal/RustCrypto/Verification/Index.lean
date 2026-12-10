module
public import RustCrypto.Verification.Message.IndexMachine
public import RustCrypto.Serialization.Index
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.AddressBridge

theorem digest_bottom_tree (d : Aeneas.Std.Array U8 32#usize) :
    (Sphincs.position (Implementation.digestFields (native d).toList).1 0).1 = MessageHashBridge.rawTree d := by
  change (Implementation.digestFields (native d).toList).1 / 1 / 32 = _
  rw [Nat.div_one,MessageHashBridge.digest_index_native]
  have := MessageHashBridge.raw_leaf_bound d
  omega

theorem digest_bottom_leaf (d : Aeneas.Std.Array U8 32#usize) :
    (Sphincs.position (Implementation.digestFields (native d).toList).1 0).2 = MessageHashBridge.rawLeaf d := by
  change ((Implementation.digestFields (native d).toList).1 / 1) % 32 = _
  rw [Nat.div_one,MessageHashBridge.digest_index_native]
  have := MessageHashBridge.raw_leaf_bound d
  omega

theorem read_array_eq {α : Type} [Inhabited α] {n : Usize} (values : Aeneas.Std.Array α n) (index : Usize)
    (hindex : index.val < n.val) : values.index_usize index = .ok (values[index.val]!) := by
  unfold Aeneas.Std.Array.index_usize
  rw [Aeneas.Std.Array.getElem?_Usize_eq]
  rw [getElem?_pos values.val index.val (by scalar_tac)]
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos values.val index.val (by scalar_tac)]

theorem bottom_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 0#usize =
    .ok (stepWord (Sphincs.layerHeights.getD 0 0)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

theorem middle_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 1#usize =
    .ok (stepWord (Sphincs.layerHeights.getD 1 0)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

theorem top_height_eq : lean_sphincs.params.LAYER_HEIGHTS.index_usize 2#usize =
    .ok (stepWord (Sphincs.layerHeights.getD 2 0)) := by
  rw [read_array_eq _ _ (by scalar_tac)]
  simp only [Aeneas.Std.Array.getElem!_Nat_eq, RustIndex.layer_heights_eq]
  rfl

theorem fors_digest_size : lean_sphincs.params.FORS_DIGEST_BYTES ⦃ out => out = 20#usize ⦄ := by
  unfold lean_sphincs.params.FORS_DIGEST_BYTES
  simp only [lean_sphincs.params.FORS_TREES, lean_sphincs.params.FORS_HEIGHT]
  step*
  apply UScalar.eq_of_val_eq
  simp_all [Nat.ceilDiv_eq_add_pred_div]

end RustCrypto.WholeVerifier

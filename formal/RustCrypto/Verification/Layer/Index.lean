module
public import RustCrypto.Verification.Layer.Input
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain

@[step] theorem take_layer_typed_spec (sourceIndex : U64) (layer : Sphincs.Layer) (index : Sphincs.Index)
    (hindex : sourceIndex.val = index.val/2^(Sphincs.bitsBelowLayer layer)) :
    lean_sphincs.params.take_layer sourceIndex (stepWord (Sphincs.layerHeight layer)) ⦃ out =>
      out.1 = stepWord (Sphincs.leafOfIndex layer index).val ∧
      out.2 = (⟨BitVec.ofNat 64 (Sphincs.treeOfIndex layer index).val⟩ : U64) ∧
      out.2.val = (Sphincs.treeOfIndex layer index).val ⦄ := by
  apply WP.spec_mono (RustIndex.take_layer_production_spec sourceIndex _ (height_production layer))
  rintro ⟨leaf,tree⟩ ⟨hl,ht⟩
  rw [height_word_val, hindex] at hl ht
  have hleaf : leaf.val = (Sphincs.leafOfIndex layer index).val := hl
  have htree : tree.val = (Sphincs.treeOfIndex layer index).val := by
    simpa only [Sphincs.treeOfIndex, Nat.div_div_eq_div_mul, Nat.pow_add] using ht
  refine ⟨?_,?_,htree⟩
  · apply UScalar.eq_of_val_eq
    change leaf.val = (Sphincs.leafOfIndex layer index).val % 4294967296
    rw [← hleaf, Nat.mod_eq_of_lt (by scalar_tac)]
  · apply UScalar.eq_of_val_eq
    change tree.val = (Sphincs.treeOfIndex layer index).val % 18446744073709551616
    rw [← htree, Nat.mod_eq_of_lt (by scalar_tac)]

end RustCrypto.LayerInput

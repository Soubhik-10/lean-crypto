module
public import RustCrypto.Verification.Layer.Input
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain

@[step] theorem take_layer_typed_spec (sourceIndex : U64) (layer : Fin 3) (index : Nat)
    (hindex : sourceIndex.val = index/2^(Sphincs.layerHeights.take layer.val).sum) :
    lean_sphincs.params.take_layer sourceIndex (stepWord (Sphincs.layerHeights.getD layer.val 0)) ⦃ out =>
      out.1.val = (Sphincs.position index layer.val).2 ∧
      out.2.val = (Sphincs.position index layer.val).1 ⦄ := by
  apply WP.spec_mono (RustIndex.take_layer_production_spec sourceIndex _ (height_production layer))
  rintro ⟨leaf,tree⟩ ⟨hl,ht⟩
  rw [height_word_val, hindex] at hl ht
  exact ⟨hl,ht⟩

end RustCrypto.LayerInput

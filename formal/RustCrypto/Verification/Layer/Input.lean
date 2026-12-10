module
public import RustCrypto.Hash.ContextFrame
public import RustCrypto.Serialization.Index
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.AddressBridge

def signature (bytes : List U8) (layer : Sphincs.Layer) : Sphincs.LayerSignature layer :=
  Sphincs.LayerSignature.ofBytes layer (bytes.map fun b => UInt8.ofBitVec b.bv)

theorem height_word_val (layer : Sphincs.Layer) : (stepWord (Sphincs.layerHeight layer)).val = Sphincs.layerHeight layer := by
  unfold Sphincs.layerHeight
  split <;> rfl

theorem height_production (layer : Sphincs.Layer) : stepWord (Sphincs.layerHeight layer) ∈ lean_sphincs.params.LAYER_HEIGHTS.val := by
  rw [RustIndex.layer_heights_eq]
  unfold Sphincs.layerHeight
  split <;> decide

theorem path_reader (bytes : List U8) (count : Nat) (hroom : 1300+18*count ≤ bytes.length) :
    18*count ≤ (bytes.drop 1300).length := by simp only [List.length_drop]; omega

end RustCrypto.LayerInput

module
public import RustCrypto.Hash.ContextFrame
public import RustCrypto.Serialization.Index
public import Mathlib.Tactic.IntervalCases
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.AddressBridge

def signature (bytes : List U8) : Sphincs.Bytes := bytes.map fun b => UInt8.ofBitVec b.bv

theorem height_word_val (layer : Fin 3) :
    (stepWord (Sphincs.layerHeights.getD layer.val 0)).val = Sphincs.layerHeights.getD layer.val 0 := by
  rcases layer with ⟨n, hn⟩
  interval_cases n <;> rfl

theorem height_production (layer : Fin 3) :
    stepWord (Sphincs.layerHeights.getD layer.val 0) ∈ lean_sphincs.params.LAYER_HEIGHTS.val := by
  rw [RustIndex.layer_heights_eq]
  rcases layer with ⟨n, hn⟩
  interval_cases n <;> decide +revert

theorem path_reader (bytes : List U8) (count : Nat) (hroom : 652+18*count ≤ bytes.length) :
    18*count ≤ (bytes.drop 652).length := by simp only [List.length_drop]; omega

end RustCrypto.LayerInput

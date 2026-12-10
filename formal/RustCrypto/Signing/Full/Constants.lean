module
public import RustCrypto.Verification.Layer.Index
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain

@[step] theorem wots_size_spec : lean_sphincs.params.WOTS_BYTES ⦃ out => out = 1300#usize ⦄ := by
  unfold lean_sphincs.params.WOTS_BYTES
  simp only [lean_sphincs.params.WOTS_CHAINS,lean_sphincs.params.NODE_BYTES]
  step*

@[step] theorem fors_size_spec : lean_sphincs.params.FORS_BYTES ⦃ out => out = 5544#usize ⦄ := by
  unfold lean_sphincs.params.FORS_BYTES lean_sphincs.params.FORS_OPENING_BYTES
  simp only [lean_sphincs.params.FORS_TREES,lean_sphincs.params.FORS_HEIGHT,lean_sphincs.params.NODE_BYTES]
  step*

@[step] theorem counter_limit_spec : lean_sphincs.signing.COUNTER_LIMIT ⦃ out => out.val = 4294967296 ⦄ := by
  unfold lean_sphincs.signing.COUNTER_LIMIT
  step as ⟨limit,hlimit⟩
  norm_num [Nat.shiftLeft_eq,U64.size,U64.numBits,UScalarTy.numBits] at hlimit
  exact hlimit

def stageOffset : Nat → Nat | 0 => 5562 | 1 => 7006 | 2 => 8450 | _ => 9930

theorem layer_offset (l : Sphincs.Layer) : stageOffset (l.val+1) = stageOffset l.val + 1300 + 18*Sphincs.layerHeight l := by
  obtain ⟨n,hn⟩ := l
  change n < 3 at hn
  interval_cases n <;> decide +revert

theorem layer_capacity (l : Sphincs.Layer) : stageOffset (l.val+1) ≤ 9930 := by
  obtain ⟨n,hn⟩ := l
  change n < 3 at hn
  interval_cases n <;> decide +revert

theorem height_index (l : Sphincs.Layer) : lean_sphincs.params.LAYER_HEIGHTS.val[l.val]! = stepWord (Sphincs.layerHeight l) := by
  rw [RustIndex.layer_heights_eq]
  obtain ⟨n,hn⟩ := l
  change n < 3 at hn
  interval_cases n <;> rfl

end RustCrypto.FullSign

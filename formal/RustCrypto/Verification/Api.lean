module
public import RustCrypto.Verification.Model
public import RustCrypto.Verification.Compare
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem matches_key_root (key : Aeneas.Std.Array U8 36#usize) (root : Aeneas.Std.Array U8 18#usize) :
    root.val = key.val.drop 18 ↔ nativeNode root = (native key).toList.drop 18 := by
  rw [nativeNode,native_list,native_list,← List.map_drop]
  constructor
  · intro h
    rw [h]
  · exact ByteBridge.native_list_injective _ _

/-- Source length rejection and final comparison composed with a backend's root-recovery proof. -/
@[step] theorem verify_with_recovery (recovery : RootContract) (key message : Aeneas.Std.Array U8 36#usize) (bytes : Slice U8) :
    lean_sphincs.verify key message bytes ⦃ out => out = expectedVerify key message bytes.val ⦄ := by
  by_cases hsize : bytes.val.length = 5646
  · have hsourceSize : Slice.len bytes = lean_sphincs.SIGNATURE_BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [lean_sphincs.SIGNATURE_BYTES] using hsize
    unfold lean_sphincs.verify
    simp only [ite_eq_left hsourceSize]
    step with recovery key message bytes hsize as ⟨root,hroot⟩
    step with option_compare_spec key root as ⟨result,hresult⟩
    rw [hresult, expected_verify_root key message bytes.val hsize, ← hroot]
    cases root with
    | none => rfl
    | some node => simp [matches_key_root key node]
  · rw [Verifier.wrong_length_rejected key message bytes hsize, WP.spec_ok]
    simp [expectedVerify, Sphincs.verifyBytes, show Sphincs.signatureByteCount = 5646 from rfl, hsize, Pure.pure]

end RustCrypto.WholeVerifier

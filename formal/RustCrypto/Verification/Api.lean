module
public import RustCrypto.Verification.Model
public import RustCrypto.Verification.Compare
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem matches_key_root (key : Aeneas.Std.Array U8 36#usize) (root : Aeneas.Std.Array U8 18#usize) :
    root.val = key.val.drop 18 ↔ nativeNode root = (publicKey key).fields.root := by
  rw [public_fields]
  change _ ↔ nativeNode root = nativeNode (MessageHashBridge.keyRoot key)
  have hkey : (MessageHashBridge.keyRoot key).val = key.val.drop 18 := by
    simp only [MessageHashBridge.keyRoot, Aeneas.Std.Array.from_val]
  rw [← hkey]
  constructor
  · intro h
    exact congrArg nativeNode (by apply Aeneas.Std.Array.ext; exact h)
  · intro h
    have he := congrArg (HashSig.littleEndianBytes 18) h
    have hb (x : Aeneas.Std.Array U8 18#usize) : HashSig.littleEndianBytes 18 (nativeNode x) = (native x).toList :=
      asBits_bytes x
    rw [hb, hb, native_list, native_list] at he
    exact ByteBridge.native_list_injective _ _ he

/-- Source length rejection and final comparison composed with a backend's root-recovery proof. -/
@[step] theorem verify_with_recovery (recovery : RootContract) (key message : Aeneas.Std.Array U8 36#usize) (bytes : Slice U8) :
    lean_sphincs.verify key message bytes ⦃ out => out = expectedVerify key message bytes.val ⦄ := by
  by_cases hsize : bytes.val.length = 9930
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
    simp [expectedVerify, hsize]

end RustCrypto.WholeVerifier

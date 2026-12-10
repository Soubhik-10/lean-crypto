module
public import RustCrypto.Signing.Full.Public
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.AddressBridge
local notation "π" => LeanVM.Semantics.keccakF1600

@[step] theorem sign_statement (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.sign secret message ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message)
        Sphincs.attemptLimit ⦄ := by
  unfold lean_sphincs.signing.sign
  step with counter_limit_spec as ⟨limit,hl⟩
  step with sign_with_limit_statement secret message limit as ⟨result,hr⟩
  have he : limit.val = Sphincs.attemptLimit := hl
  exact he ▸ hr

private theorem signature_bytes (v : Vector UInt8 5646) : (Sphincs.Signature.ofBytes v.toList).bytes.toList = v.toList := by
  have h : (Sphincs.Signature.ofBytes v.toList).bytes = v := by
    apply Vector.ext
    intro i hi
    have hi' : i < 5646 := hi
    simp only [Sphincs.Signature.ofBytes, Vector.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by simpa only [Vector.length_toList] using hi'), Vector.getElem_toList]
    rfl
  rw [h]
  rfl

theorem sign_release (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.sign secret message ⦃ out =>
      (nativeResult out).toOption = (Sphincs.sign (m := Id) π (SigningBytes.statementSeed secret)
        (MessageHashBridge.asMessage message)).map (fun sig => sig.bytes.toList) ⦄ := by
  apply WP.spec_mono (sign_statement secret message)
  intro out hr
  have h := default_release (KeyGen.derived (SigningBytes.statementSeed secret)) (MessageHashBridge.asMessage message)
  change (signBounded _ _ Sphincs.attemptLimit).toOption = _ at h
  rw [← hr] at h
  change _ = ((Sphincs.signBytes (m := Id) π (KeyGen.derived (SigningBytes.statementSeed secret))
    (MessageHashBridge.asMessage message).bytes.toList).map Sphincs.Signature.ofBytes).map _
  rw [← h]
  cases out with
  | Ok bytes => simp only [nativeResult,Except.toOption,Option.map_some,signature_bytes]
  | Err e => cases e <;> rfl

end RustCrypto.FullSign

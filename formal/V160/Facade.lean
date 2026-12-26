module
public import LeanSphincs.SignPrepared
public import V160.Adapter
public import FacadeBindings

@[expose] public section
noncomputable section
namespace V160.Facade
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig Source
attribute [local irreducible] signing.SigningKey.sign verify run Spec.keygen

local notation "Bytes40" => Block 40#usize
abbrev signer :=
  lean_crypto.lean_sphincs.v160.signing.SigningKey.Insts.Lean_cryptoTraitsSignerFixedBytes40FixedBytes6772VerifyingKeySignError

abbrev verifier := lean_crypto.sphincs.VerifyingKey.Insts.Lean_cryptoTraitsVerifierFixedBytes40

theorem scheme_tags (sk : signing.SigningKey) (pk : Bytes40) :
    signer.scheme sk = ok .LeanSphincs160 ∧ verifier.scheme pk = ok .LeanSphincs160 := by
  constructor <;> rfl

theorem key_bytes (sk : signing.SigningKey) (pk : Bytes40) :
    signer.verifying_key sk = ok sk.public_key ∧
    lean_crypto.sphincs.VerifyingKey.Insts.CoreConvertFromFixedBytes40.«from» pk = ok pk ∧
    signer.coreconvertAsRefSelf_VerifyingKeySliceU8Inst.as_ref pk = ok pk.to_slice := by
  refine ⟨?_, rfl, rfl⟩
  change (do let fb ← signing.SigningKey.impl.public_key sk
             core.convert.IntoFrom.into
               lean_crypto.sphincs.VerifyingKey.Insts.CoreConvertFromFixedBytes40 fb) = _
  simp [signing.SigningKey.impl.public_key, core.convert.IntoFrom.into,
    lean_crypto.sphincs.VerifyingKey.Insts.CoreConvertFromFixedBytes40.from]

/-- Forward the original 40-byte block, including indices 36 through 39.
    Equality of Rust results preserves every byte and both search errors
    with the exact failing layer. No success premise is needed. -/
theorem sign_exact (sk : signing.SigningKey) (msg : Bytes40) :
    signer.sign sk msg = signing.SigningKey.sign sk msg := by rfl

theorem generated_sign (seed : Block 32#usize) (msg : Bytes40) :
    (do let sk ← signing.SigningKey.from_seed seed
        signer.sign sk msg) ⦃ out =>
      signedBytes out = signDetailed
        (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 (messageOf msg) ⦄ := by
  have result := sign_reference seed msg
  rw [← cached_eq_one_shot] at result
  exact result

theorem verify_exact (pk msg : Bytes40) (sig : Slice U8) :
    verifier.verify pk msg sig = ok (run (Spec.verify (native pk.val) (native msg.val)
      (native sig.val))) := by
  exact verify_reference pk msg sig

theorem reject_length (pk msg : Bytes40) (sig : Slice U8) (h : sig.val.length ≠ 6772) :
    verifier.verify pk msg sig = ok false := wrong_length pk msg sig h

def field (b : Bytes40) : LeanCrypto.Field 40 := ⟨(native b.val).toArray, by simp [native]⟩

theorem adapter (pk msg : Bytes40) (sig : Slice U8) :
    verifier.verify pk msg sig =
      ok (Adapters.V160.verify recover (field pk) (field msg) (native sig.val)) := by
  rw [verify_exact, adapter_verify]
  simp only [field, _root_.Vector.toList, List.toList_toArray]

/-- Use the key returned by the generated trait method and the signature's
    AsRef implementation for the successful signing round trip. -/
theorem roundtrip (seed : Block 32#usize) (sk : signing.SigningKey) (msg : Bytes40)
    (sig : Block 6772#usize) (hk : signing.SigningKey.from_seed seed = ok sk)
    (hs : signer.sign sk msg = ok (.Ok sig)) :
    (do let vk ← signer.verifying_key sk
        let raw ← signer.coreconvertAsRefSelf_SignatureSliceU8Inst.as_ref sig
        signer.VerifierInst.verify vk msg raw) = ok true := by
  have pk := prepared_keygen seed
  rw [hk, WP.spec_ok] at pk
  have signed := generated_sign seed msg
  rw [hk, bind_ok, hs, WP.spec_ok] at signed
  rw [(key_bytes sk msg).1, bind_ok]
  have raw : signer.coreconvertAsRefSelf_SignatureSliceU8Inst.as_ref sig = ok sig.to_slice := by rfl
  rw [raw, bind_ok]
  change verify sk.public_key msg sig.to_slice = ok true
  apply verify_signed sk.public_key msg sig.to_slice ⟨(native seed.val).toArray, by simp [native]⟩
    (messageOf msg) (by simp [messageOf])
  · simpa only [_root_.Vector.toList, List.toList_toArray] using pk.2.1
  · rw [← sign_erasure]
    simp [_root_.Vector.toList, ← signed, signedBytes, Aeneas.Std.Array.to_slice, Except.toOption]

end V160.Facade

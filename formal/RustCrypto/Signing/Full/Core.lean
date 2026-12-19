module
public import RustCrypto.Signing.Full.Public
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.AddressBridge
local notation "π" => LeanVM.Semantics.keccakF1600

theorem signing_key_debug (cached : lean_sphincs.signing.SigningKey) (f : core.fmt.Formatter) :
    lean_sphincs.signing.SigningKey.Insts.CoreFmtDebug.fmt cached f =
      core.fmt.Formatter.write_str f (toStr "SigningKey { .. }") := rfl

@[step] theorem cached_public_key_statement (cached : lean_sphincs.signing.SigningKey)
    (hc : prepared cached.seed cached.public_key cached.top) :
    lean_sphincs.signing.SigningKey.impl.public_key cached ⦃ out =>
      (native out).toList = (Sphincs.keygen (m := Id) π (SigningBytes.statementSeed cached.seed)).1.bytes.toList ⦄ := by
  let key := KeyGen.derived (SigningBytes.statementSeed cached.seed)
  obtain ⟨_,hs,hroot⟩ := hc
  obtain ⟨_,_,_,_,_,_,_,hpub⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed cached.seed)
  have hbytes : (native cached.public_key).toList = key.publicSeed ++ key.root := by
    rw [native_list, MessageHashBridge.public_key_parts cached.public_key, List.map_append]
    simp only [native_list] at hs hroot
    exact congrArg₂ List.append hs hroot
  simp only [lean_sphincs.signing.SigningKey.impl.public_key, WP.spec_ok]
  rw [hpub, ← hbytes, KeyGen.pk_bytes]

@[step] theorem cached_sign_statement (cached : lean_sphincs.signing.SigningKey)
    (message : Aeneas.Std.Array U8 36#usize) (hc : prepared cached.seed cached.public_key cached.top) :
    lean_sphincs.signing.SigningKey.sign cached message ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed cached.seed) (MessageHashBridge.asMessage message)
        Sphincs.attemptLimit ⦄ := by
  unfold lean_sphincs.signing.SigningKey.sign
  let key := KeyGen.derived (SigningBytes.statementSeed cached.seed)
  obtain ⟨_,hP,hK,_,_,_,_,_⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed cached.seed)
  step with SigningBytes.expand_key_spec cached.seed as ⟨seed,prf,hpk,hprf⟩
  have hpk' : (native seed).toList = key.publicSeed := hpk.trans hP.symm
  have hprf' : (native prf).toList = key.prfKey := hprf.trans hK.symm
  step with MessageHashBridge.randomizer_statement_spec prf seed message as ⟨initial,hinit⟩
  rw [hprf',hpk'] at hinit
  step with counter_limit_spec as ⟨limit,hl⟩
  step with sign_prepared_statement cached.seed message limit cached.public_key cached.top initial hc hinit as ⟨result,hr⟩
  have he : limit.val = Sphincs.attemptLimit := hl
  exact he ▸ hr

@[step] theorem sign_statement (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.sign secret message ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message)
        Sphincs.attemptLimit ⦄ := by
  unfold lean_sphincs.signing.sign
  step with counter_limit_spec as ⟨limit,hl⟩
  step with sign_with_limit_statement secret message limit as ⟨result,hr⟩
  have he : limit.val = Sphincs.attemptLimit := hl
  exact he ▸ hr

theorem signature_bytes (v : Vector UInt8 5646) : (Sphincs.Signature.ofBytes v.toList).bytes.toList = v.toList := by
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

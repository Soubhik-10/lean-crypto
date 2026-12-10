module
public import RustCrypto.Correctness.Signing.Success
public import RustCrypto.Signing.Full.Public
public import RustCrypto.Verification.Api
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.CanonicalCorrectness
open RustCrypto.AddressBridge

theorem successful_source_bytes_verify (secret : Aeneas.Std.Array U8 32#usize)
    (message key : Aeneas.Std.Array U8 36#usize) (signed : Aeneas.Std.Array U8 5646#usize) (limit : Nat)
    (hkey : (native key).toList = (Sphincs.keygen (m := Id) LeanVM.Semantics.keccakF1600
      (SigningBytes.statementSeed secret)).1.bytes.toList)
    (hsuccess : FullSign.signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message) limit =
      .ok (native signed).toList) : WholeVerifier.expectedVerify key message signed.val = true := by
  unfold WholeVerifier.expectedVerify
  rw [hkey,← native_list signed]
  exact native_sign_success _ _ _ _ hsuccess

def signVerifyWithLimit (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) (limit : U64) :
    Result (core.result.Result Bool lean_sphincs.signing.SignError) := do
  let key ← lean_sphincs.signing.key_gen secret
  let result ← lean_sphincs.signing.sign_with_limit secret message limit
  match result with
  | .Err error => ok (.Err error)
  | .Ok signed =>
    let accepted ← lean_sphincs.verify key message signed.to_slice
    ok (.Ok accepted)

@[step] theorem sign_with_limit_roundtrip_with_contract (recovery : WholeVerifier.RootContract)
    (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) (limit : U64) :
    signVerifyWithLimit secret message limit ⦃ out => match out with
      | .Err _ => True
      | .Ok accepted => accepted = true ⦄ := by
  unfold signVerifyWithLimit
  step with KeyGen.key_gen_statement secret as ⟨key,hkey⟩
  step with FullSign.sign_with_limit_statement secret message limit as ⟨result,hsign⟩
  cases result with
  | Err error => simp only [WP.spec_ok]
  | Ok signed =>
    have hv := successful_source_bytes_verify secret message key signed limit.val hkey hsign.symm
    step with WholeVerifier.verify_with_recovery recovery key message signed.to_slice as ⟨accepted,haccepted⟩
    simp only [Aeneas.Std.Array.to_slice, Slice.from_val] at haccepted
    exact haccepted.trans hv

def signVerify (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    Result (core.result.Result Bool lean_sphincs.signing.SignError) := do
  let key ← lean_sphincs.signing.key_gen secret
  let result ← lean_sphincs.signing.sign secret message
  match result with
  | .Err error => ok (.Err error)
  | .Ok signed =>
    let accepted ← lean_sphincs.verify key message signed.to_slice
    ok (.Ok accepted)

@[step] theorem sign_roundtrip_with_contract (recovery : WholeVerifier.RootContract)
    (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    signVerify secret message ⦃ out => match out with
      | .Err _ => True
      | .Ok accepted => accepted = true ⦄ := by
  have hw : lean_sphincs.signing.COUNTER_LIMIT = ok 4294967296#u64 := by
    unfold lean_sphincs.signing.COUNTER_LIMIT
    rfl
  simpa only [signVerify, signVerifyWithLimit, lean_sphincs.signing.sign, hw, bind_ok] using
    sign_with_limit_roundtrip_with_contract recovery secret message 4294967296#u64

end RustCrypto.CanonicalCorrectness

module
public import RustCrypto.Verification.Message.Bridge
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge
open RustCrypto.AddressBridge

def keySeed (key : Aeneas.Std.Array U8 36#usize) : Aeneas.Std.Array U8 18#usize :=
  Aeneas.Std.Array.from (key.val.take 18) (by simp)

def keyRoot (key : Aeneas.Std.Array U8 36#usize) : Aeneas.Std.Array U8 18#usize :=
  Aeneas.Std.Array.from (key.val.drop 18) (by simp)

theorem public_key_parts (key : Aeneas.Std.Array U8 36#usize) :
    key.val = (keySeed key).val ++ (keyRoot key).val := by
  simpa only [keySeed, keyRoot, Aeneas.Std.Array.from_val] using (List.take_append_drop 18 key.val).symm

def digestInput (key message : Aeneas.Std.Array U8 36#usize) (rho : Aeneas.Std.Array U8 18#usize) :=
  Sphincs.messageDigestInput (native rho).toList (native (keySeed key)).toList (native (keyRoot key)).toList
    (asMessage message).bytes.toList

theorem message_input (key message : Aeneas.Std.Array U8 36#usize) (rho : Aeneas.Std.Array U8 18#usize) :
    (rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val).map
      (fun b => UInt8.ofBitVec b.bv) = digestInput key message rho := by
  unfold digestInput Sphincs.messageDigestInput
  have hf := framed_message message
  have hk := congrArg (List.map (fun b : U8 => UInt8.ofBitVec b.bv)) (public_key_parts key)
  simp only [List.map_append, List.append_assoc, native_list] at hf hk ⊢
  rw [hf, hk, List.append_assoc]

/-- The source call hashes the entire release preimage once and returns all 32 bytes. -/
@[step] theorem message_digest_keccak_spec (key message : Aeneas.Std.Array U8 36#usize)
    (rho : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest key message rho ⦃ out =>
      (native out).toList = Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 (digestInput key message rho) ⦄ := by
  apply WP.spec_mono (RustCrypto.message_digest_spec key message rho)
  intro out hout
  simp only [native_list, hout, ← message_input]
  simpa only [native_list] using RustCrypto.TweakableBridge.digest_statement
    (rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val)

@[step] theorem message_digest_statement_spec (key message : Aeneas.Std.Array U8 36#usize)
    (rho : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest key message rho ⦃ out =>
      Implementation.digestFields (native out).toList =
        Sphincs.messageDigest (m := Id) LeanVM.Semantics.keccakF1600 (native rho).toList
          (native (keySeed key)).toList (native (keyRoot key)).toList (asMessage message).bytes.toList ⦄ := by
  apply WP.spec_mono (message_digest_keccak_spec key message rho)
  intro out hout
  rw [hout, Implementation.messageDigest_eq]
  rfl

end RustCrypto.MessageHashBridge

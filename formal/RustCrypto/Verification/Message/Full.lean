module
public import RustCrypto.Verification.Message.Bridge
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
  Sphincs.Verification.messageDigestInput (asBits rho) (asBits (keySeed key)) (asBits (keyRoot key)) (asMessage message)

theorem message_input (key message : Aeneas.Std.Array U8 36#usize) (rho : Aeneas.Std.Array U8 18#usize) :
    (rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val).map
      (fun b => UInt8.ofBitVec b.bv) = digestInput key message rho := by
  unfold digestInput Sphincs.Verification.messageDigestInput
  have hb (x : Aeneas.Std.Array U8 18#usize) : HashSig.littleEndianBytes 18 (asBits x) = (native x).toList := asBits_bytes x
  rw [← framed_message, hb, hb, hb,
    public_key_parts key]
  simp only [List.map_append, native_list, List.append_assoc]

/-- The two production calls use X and X ++ [1], in order, and contribute 32 and 7 bytes. -/
@[step] theorem message_digest_keccak_spec (key message : Aeneas.Std.Array U8 36#usize)
    (rho : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest key message rho ⦃ out =>
      let x := digestInput key message rho
      (native out).toList = (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨x.toArray⟩).toList ++
        (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨(x ++ [1]).toArray⟩).toList.take 7 ⦄ := by
  apply WP.spec_mono (RustCrypto.message_digest_spec key message rho)
  intro out hout
  let input := rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val
  change out.val = (digest input).val ++ (digest (input ++ [1#u8])).val.take 7 at hout
  have h := message_input key message rho
  change input.map (fun b => UInt8.ofBitVec b.bv) = _ at h
  have pack (xs : List U8) : RustCrypto.bytes xs = ⟨(xs.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩ := by
    simp [RustCrypto.bytes, ByteBridge.byte_native_eq]
  rw [native_list, hout, List.map_append, List.map_take, ByteBridge.digest_native, ByteBridge.digest_native]
  simp only [pack, List.map_append, h, List.map_cons, List.map_nil]
  rfl

end RustCrypto.MessageHashBridge

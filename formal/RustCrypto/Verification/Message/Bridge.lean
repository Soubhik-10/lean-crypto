module
public import RustCrypto.Signing.Bytes
public import RustCrypto.Hash.TweakableBridge
public import RustCrypto.Common.ByteRelations
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge
open RustCrypto.AddressBridge

def asMessage (message : Aeneas.Std.Array U8 36#usize) : HashSig.Message := ⟨native message⟩

theorem framed_message (message : Aeneas.Std.Array U8 36#usize) :
    ([0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val).map (fun b => UInt8.ofBitVec b.bv) =
      Sphincs.framedMessage (asMessage message) := by
  have hc : lean_sphincs.params.CONTEXT.val.map (fun b => UInt8.ofBitVec b.bv) = Sphincs.contextString := by
    simp only [lean_sphincs.params.CONTEXT]
    decide +kernel
  simp only [List.map_append, Sphincs.framedMessage, asMessage, native_list, List.append_assoc, hc]
  rfl

private theorem bytes_data (xs : List U8) :
    (RustCrypto.bytes xs).data.toList = xs.map (fun b => UInt8.ofBitVec b.bv) := by
  simp [RustCrypto.bytes, ByteBridge.byte_native_eq]

theorem randomizer_input (prf : Aeneas.Std.Array U8 32#usize) (seed : Aeneas.Std.Array U8 18#usize)
    (message : Aeneas.Std.Array U8 36#usize) :
    (RustCrypto.bytes (prf.val ++ seed.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val)).data.toList =
      HashSig.littleEndianBytes 32 (asBits prf) ++ HashSig.littleEndianBytes 18 (asBits seed) ++
        Sphincs.framedMessage (asMessage message) := by
  have hp : HashSig.littleEndianBytes 32 (asBits prf) = (native prf).toList := asBits_bytes prf
  have hs : HashSig.littleEndianBytes 18 (asBits seed) = (native seed).toList := asBits_bytes seed
  rw [← framed_message, bytes_data, hp, hs]
  simp only [List.map_append, native_list, List.append_assoc]

/-- The production randomizer is the release PRF for every secret, public seed and message. -/
@[step] theorem randomizer_statement_spec (prf : Aeneas.Std.Array U8 32#usize) (seed : Aeneas.Std.Array U8 18#usize)
    (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.randomizer prf seed message ⦃ out =>
      RustCrypto.TweakableBridge.nativeNode out =
        Sphincs.KeyGenerationAndSigning.prfMessage (m := Id) LeanVM.Semantics.keccakF1600
          (asBits prf) (asBits seed) (asMessage message) ⦄ := by
  apply WP.spec_mono (SigningBytes.randomizer_spec prf seed message)
  intro out hout
  change HashSig.ofLittleEndianBytes 18 (native out).toList = _
  rw [native_list, hout, RustCrypto.TweakableBridge.truncated_digest]
  change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 _)
  have h := randomizer_input prf seed message
  rw [bytes_data] at h
  rw [h]

end RustCrypto.MessageHashBridge

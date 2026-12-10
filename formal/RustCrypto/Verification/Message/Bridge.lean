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
      Sphincs.messageFrame ++ (asMessage message).bytes.toList := by
  have hc : lean_sphincs.params.CONTEXT.val.map (fun b => UInt8.ofBitVec b.bv) = Sphincs.contextString := by
    simp only [lean_sphincs.params.CONTEXT]
    decide +kernel
  simp only [List.map_append, Sphincs.messageFrame, asMessage, native_list, hc]
  rfl

/-- Initial PRF output consumed by the release's randomizer search. -/
@[step] theorem randomizer_statement_spec (prf : Aeneas.Std.Array U8 32#usize) (seed : Aeneas.Std.Array U8 18#usize)
    (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.randomizer prf seed message ⦃ out =>
      RustCrypto.TweakableBridge.nativeNode out =
        (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600
          ((native prf).toList ++ (native seed).toList ++ Sphincs.messageFrame ++ (asMessage message).bytes.toList)).take 18 ⦄ := by
  apply WP.spec_mono (SigningBytes.randomizer_spec prf seed message)
  intro out hout
  rw [RustCrypto.TweakableBridge.nativeNode, native_list, hout, RustCrypto.TweakableBridge.truncated_digest]
  have hf := framed_message message
  simp only [List.map_append, List.append_assoc, native_list] at hf ⊢
  rw [hf]

end RustCrypto.MessageHashBridge

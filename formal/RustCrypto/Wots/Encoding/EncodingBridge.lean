module
public import RustCrypto.Wots.Encoding.CounterSearch
public import RustCrypto.Wots.Encoding.CodewordBridge
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem node_bytes (value : CounterSearch.Node) : Codeword.digestBytes (nativeNode value) = value := by
  apply Aeneas.Std.Array.ext
  have h : HashSig.littleEndianBytes 18 (nativeNode value) = (native value).toList := asBits_bytes value
  rw [Codeword.digestBytes, Aeneas.Std.Array.from_val, h, native_list]
  simp only [List.map_map, Function.comp_def]
  change value.val.map id = value.val
  simp

/-- The translated counter candidate uses the release encoding address and big-endian counter. -/
theorem encoded_statement (headBytes : List U8) (message : CounterSearch.Node) (counter : U32)
    (seed : Sphincs.PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes) :
    nativeNode (CounterSearch.encoded headBytes message (core.num.U32.to_be_bytes counter)) =
      Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed (.encoding layer tree leaf)
        (HashSig.littleEndianBytes 18 (nativeNode message) ++ HashSig.bigEndianBytes 4 counter.bv) := by
  have hm : HashSig.littleEndianBytes 18 (nativeNode message) = (native message).toList := asBits_bytes message
  change HashSig.ofLittleEndianBytes 18 (native _).toList = _
  rw [native_list, CounterSearch.encoded, Aeneas.Std.Array.from_val, truncated_digest, List.map_append, List.map_append,
    hprefix, ← native_list (core.num.U32.to_be_bytes counter), be32]
  change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600
    (Sphincs.addressedHashInput seed (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0) _))
  rw [Sphincs.addressedHashInput, hm, native_list]
  simp only [List.append_assoc]

end RustCrypto.WotsEthlib

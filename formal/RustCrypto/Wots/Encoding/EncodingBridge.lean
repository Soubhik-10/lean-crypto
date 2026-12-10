module
public import RustCrypto.Wots.Encoding.CounterSearch
public import RustCrypto.Wots.Encoding.CodewordBridge
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

/-- The translated counter trial hashes the release address, message and big-endian counter. -/
theorem encoded_statement (headBytes : List U8) (message : CounterSearch.Node) (counter : U32)
    (seed : Sphincs.Bytes) (layer tree leaf : Nat)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf) :
    nativeNode (CounterSearch.encoded headBytes message (core.num.U32.to_be_bytes counter)) =
      (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600
        (seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf ++ nativeNode message ++
          Sphincs.bigEndian 4 counter.val)).take 18 := by
  change (CounterSearch.encoded _ _ _).val.map _ = _
  rw [CounterSearch.encoded, Aeneas.Std.Array.from_val, truncated_digest, List.map_append, List.map_append,
    hprefix, ← native_list (core.num.U32.to_be_bytes counter), be32]
  rfl

end RustCrypto.WotsEthlib

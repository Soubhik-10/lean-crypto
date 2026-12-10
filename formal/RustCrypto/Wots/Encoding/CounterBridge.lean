module
public import RustCrypto.Wots.Encoding.EncodingBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.TweakableBridge

def digitValues (digits : CounterSearch.Digits) : List Nat := digits.val.map UScalar.val

theorem accept_statement (headBytes : List U8) (message : CounterSearch.Node) (counter : U32)
    (seed : Sphincs.Bytes) (layer tree leaf : Nat)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf) :
    (CounterSearch.accept headBytes message counter).map digitValues =
      let ds := Sphincs.digits (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf
        (nativeNode message) (Sphincs.bigEndian 4 counter.val)
      if ds.sum = Sphincs.targetSum then some ds else none := by
  let code := CounterSearch.encoded headBytes message (core.num.U32.to_be_bytes counter)
  let input := seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf ++ nativeNode message ++
    Sphincs.bigEndian 4 counter.val
  let hash : List UInt8 := Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 input
  have hlen : hash.length = 32 := by
    simp [hash,Sphincs.keccak,LeanVM.Protocol.KeccakHash.digestBytes,LeanVM.Protocol.KeccakHash.wordBytes,Functor.map]
  have hd := Codeword.codeword_decodeDigest code hash hlen (encoded_statement headBytes message counter seed layer tree leaf hprefix)
  obtain ⟨out,hout,hdecoded⟩ := WP.spec_exists (WP.spec_and (Codeword.codeword_spec code) hd)
  rw [hout] at hdecoded
  change (CounterSearch.accept _ _ _).map digitValues = if (Implementation.digitsOfHash hash).sum = Sphincs.targetSum
    then some (Implementation.digitsOfHash hash) else none
  unfold digitValues CounterSearch.accept
  exact hdecoded

end RustCrypto.WotsEthlib

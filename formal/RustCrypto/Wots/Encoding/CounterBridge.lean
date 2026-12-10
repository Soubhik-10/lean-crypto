module
public import RustCrypto.Wots.Encoding.EncodingBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.TweakableBridge

def digitValues (digits : CounterSearch.Digits) : List Nat := digits.val.map UScalar.val

def statementDigits (digits : Sphincs.Encoding) : List Nat := List.ofFn (fun i => (digits i).val)

/-- Each source trial gives the same rejection or the same 72 chain lengths as the release. -/
theorem accept_statement (headBytes : List U8) (message : CounterSearch.Node) (counter : U32)
    (seed : Sphincs.PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes) :
    (CounterSearch.accept headBytes message counter).map digitValues =
      (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf
        (nativeNode message) counter.bv).map statementDigits := by
  let code := CounterSearch.encoded headBytes message (core.num.U32.to_be_bytes counter)
  let hashed := Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed
    (.encoding layer tree leaf) (HashSig.littleEndianBytes 18 (nativeNode message) ++ HashSig.bigEndianBytes 4 counter.bv)
  have hcode : nativeNode code = hashed := encoded_statement headBytes message counter seed layer tree leaf hprefix
  have htrial : Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf
      (nativeNode message) counter.bv = Sphincs.TargetSum.decodeDigest hashed := rfl
  have href := Codeword.codeword_decodeDigest (nativeNode code)
  rw [node_bytes] at href
  obtain ⟨out, hout, hdecoded⟩ := WP.spec_exists (WP.spec_and (Codeword.codeword_spec code) href)
  rw [hout] at hdecoded
  rw [htrial, ← hcode]
  delta digitValues statementDigits
  simpa only [CounterSearch.accept, code] using hdecoded

end RustCrypto.WotsEthlib

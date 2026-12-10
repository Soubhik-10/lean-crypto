module
public import RustCrypto.Wots.Encoding.CounterBytes
public import RustCrypto.Wots.Encoding.EncodingBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def counterBytes (bytes : List U8) : Aeneas.Std.Array U8 4#usize :=
  Aeneas.Std.Array.from (List.ofFn (fun i : Fin 4 => bytes[i.val]!)) (by simp)

theorem counterBytes_val (bytes : List U8) (hroom : 4 ≤ bytes.length) : (counterBytes bytes).val = bytes.take 4 := by
  apply List.ext_getElem
  · simp only [counterBytes,Aeneas.Std.Array.from_val,List.length_ofFn,List.length_take]
    omega
  · intro i hi hother
    simp only [counterBytes,Aeneas.Std.Array.from_val,List.getElem_ofFn,List.getElem_take]
    rw [getElem!_pos bytes i (by simp only [List.length_take] at hother; omega)]

def nativeCounter (bytes : List U8) : Sphincs.EncodingCounter := (core.num.U32.from_be_bytes (counterBytes bytes)).bv

def encoding (bytes : List U8) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (message : Node) : Option Sphincs.Encoding :=
  Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
    (asBits message) (nativeCounter bytes)

def expectedLeaf (bytes : List U8) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (message : Node) : Option Sphincs.Digest :=
  if 1300 ≤ bytes.length then Sphincs.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600
    (asBits seed) layer tree leaf (asBits message) (nativeCounter bytes)
    (Sphincs.digestsOfPayload 72 ((bytes.drop 4).map (fun b => UInt8.ofBitVec b.bv))) else none

def consumed (bytes : List U8) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (message : Node) : Nat :=
  if bytes.length < 4 then 0 else if (encoding bytes seed layer tree leaf message).isNone then 4
  else 4 + 18 * min 72 ((bytes.length-4)/18)

@[step] theorem encode_counter_spec (address : Address) (counter : Aeneas.Std.Array U8 4#usize) (message seed : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 (asBits seed) ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes) :
    lean_sphincs.hash.HashContext.encode address message counter ⦃ out =>
      Sphincs.TargetSum.decodeDigest (asBits out.1) =
        Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
          (asBits message) (core.num.U32.from_be_bytes counter).bv ∧ out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (CounterSearch.encode_node_spec address message counter)
  rintro ⟨code,next⟩ ⟨hcode,hnext⟩
  have h := encoded_statement (address.val.take 40) message (core.num.U32.from_be_bytes counter)
    (asBits seed) layer tree leaf hprefix
  rw [counter_bytes_roundtrip, ← hcode] at h
  constructor
  · change Sphincs.TargetSum.decodeDigest (nativeNode code) = _
    rw [h]
    rfl
  · exact hnext

@[step] theorem codeword_native_spec (code : Node) : lean_sphincs.wots.codeword code ⦃ out =>
    out.map (fun digits => digits.val.map UScalar.val) =
      (Sphincs.TargetSum.decodeDigest (asBits code)).map (fun word => List.ofFn fun i => (word i).val) ⦄ := by
  have h := Codeword.codeword_decodeDigest (asBits code)
  rw [node_bytes code] at h
  exact h

end RustCrypto.WotsRecover

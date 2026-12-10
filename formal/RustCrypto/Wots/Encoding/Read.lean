module
public import RustCrypto.Wots.Encoding.CounterBytes
public import RustCrypto.Wots.Encoding.CounterBridge
public import RustCrypto.Wots.Prf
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

def accepted (code : Node) : Option (List Nat) :=
  if Codeword.sumPrefix (Codeword.expectedDigits code) 36 = 340
  then some ((Codeword.expectedDigits code).val.map UScalar.val) else none

def encoding (bytes : List U8) (seed : Node) (layer tree leaf : Nat) (message : Node) : Option (List Nat) :=
  let ds := Sphincs.digits (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf (nativeNode message)
    ((bytes.take 4).map (fun b => UInt8.ofBitVec b.bv))
  if ds.sum = Sphincs.targetSum then some ds else none

def expectedLeaf (bytes : List U8) (seed : Node) (layer tree leaf : Nat) (message : Node) : Option Sphincs.Bytes :=
  if 652 ≤ bytes.length then (encoding bytes seed layer tree leaf message).map fun word =>
    Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
      (Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf)
      (List.ofFn (endVector (bytes.drop 4) word seed layer tree leaf)).flatten
  else none

def consumed (bytes : List U8) (seed : Node) (layer tree leaf : Nat) (message : Node) : Nat :=
  if bytes.length < 4 then 0 else if (encoding bytes seed layer tree leaf message).isNone then 4
  else 4 + 18 * min 36 ((bytes.length-4)/18)

@[step] theorem encode_counter_spec (address : Address) (bytes : List U8) (message seed : Node) (layer tree leaf : Nat)
    (hroom : 4 ≤ bytes.length) (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      nativeNode seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf) :
    lean_sphincs.hash.HashContext.encode address message (counterBytes bytes) ⦃ out =>
      accepted out.1 = encoding bytes seed layer tree leaf message ∧ out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (CounterSearch.encode_node_spec address message (counterBytes bytes))
  rintro ⟨code,next⟩ ⟨hcode,hnext⟩
  refine ⟨?_,hnext⟩
  let counter := core.num.U32.from_be_bytes (counterBytes bytes)
  have ha := accept_statement (address.val.take 40) message counter (nativeNode seed) layer tree leaf hprefix
  have hc : core.num.U32.to_be_bytes counter = counterBytes bytes := counter_bytes_roundtrip _
  rw [←be32 counter,hc,native_list,counterBytes_val bytes hroom] at ha
  unfold CounterSearch.accept at ha
  rw [hc,←hcode] at ha
  unfold accepted encoding
  by_cases hs : Codeword.sumPrefix (Codeword.expectedDigits code) 36 = 340 <;>
    simpa only [hs,ite_true,ite_false,Option.map_some,Option.map_none,digitValues] using ha

@[step] theorem codeword_native_spec (code : Node) : lean_sphincs.wots.codeword code ⦃ out =>
    out.map (fun ds => ds.val.map UScalar.val) = accepted code ⦄ := by
  apply WP.spec_mono (Codeword.codeword_spec code)
  intro out hout
  rw [hout,accepted]
  split <;> rfl

theorem expectedLeaf_full (bytes : List U8) (seed : Node) (layer tree leaf : Nat) (message : Node)
    (h : 652 ≤ bytes.length) :
    expectedLeaf bytes seed layer tree leaf message = Sphincs.wotsPublicKeyFromSignature (m := Id)
      LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf (nativeNode message)
        ((bytes.take 652).map (fun b => UInt8.ofBitVec b.bv)) := by
  rw [expectedLeaf,ite_eq_left h]
  unfold Sphincs.wotsPublicKeyFromSignature encoding
  simp only [←List.map_take,List.take_take,show min 4 652 = 4 by decide,←List.map_drop,List.drop_take,
    Bind.bind,Pure.pure]
  split
  · rename_i hsum
    simp only [ite_eq_right (not_not_intro hsum),Functor.map]
    rw [canonical_ends (bytes.drop 4) seed layer tree leaf _ (by simp; omega)]
    rfl
  · simp

end RustCrypto.WotsRecover

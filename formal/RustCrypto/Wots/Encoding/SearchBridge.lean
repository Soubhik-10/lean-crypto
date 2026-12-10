module
public import RustCrypto.Wots.Encoding.CounterBridge
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.TweakableBridge
attribute [local irreducible] Sphincs.Verification.encode
set_option maxHeartbeats 500000

theorem search_statement (headBytes : List U8) (message : CounterSearch.Node)
    (seed : Sphincs.PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes) (fuel start : Nat) :
    (CounterSearch.search headBytes message start fuel).map (fun (counter, digits) => (counter.bv, digitValues digits)) =
      (Implementation.search (fun n => Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600
        seed layer tree leaf (nativeNode message) (BitVec.ofNat 32 n)) fuel start).map
          (fun (n, digits) => (BitVec.ofNat 32 n, statementDigits digits)) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [CounterSearch.search_succ, Implementation.search]
    have ha := accept_statement headBytes message (CounterSearch.counterWord start) seed layer tree leaf hprefix
    change _ = (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600
      seed layer tree leaf (nativeNode message) (BitVec.ofNat 32 start)).map statementDigits at ha
    cases hs : CounterSearch.accept headBytes message (CounterSearch.counterWord start) <;>
      cases hr : Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600
        seed layer tree leaf (nativeNode message) (BitVec.ofNat 32 start) <;>
      simp only [hs, hr, Option.map_none, Option.map_some, reduceCtorEq, Option.some.injEq] at ha ⊢
    · exact ih (start+1)
    · rw [ha]
      rfl

/-- Every bounded source search returns the release's first accepted counter and codeword, or exhaustion. -/
@[step] theorem find_encoding_statement_spec (address : CounterSearch.Address) (message : CounterSearch.Node)
    (limit : U64) (seed : Sphincs.PublicParameter) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes) :
    lean_sphincs.wots.find_encoding address message limit ⦃ out =>
      out.1.map (fun (counter, digits) => (counter.bv, digitValues digits)) =
        (Implementation.search (fun n => Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600
          seed layer tree leaf (nativeNode message) (BitVec.ofNat 32 n)) limit.val 0).map
            (fun (n, digits) => (BitVec.ofNat 32 n, statementDigits digits)) ∧
      out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (CounterSearch.find_encoding_spec address message limit)
  rintro ⟨result,next⟩ ⟨hout,hhead⟩
  rw [hout]
  exact ⟨search_statement _ _ _ _ _ _ hprefix _ _, hhead⟩

end RustCrypto.WotsEthlib

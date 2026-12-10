module
public import RustCrypto.Wots.Encoding.CounterBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.TweakableBridge
attribute [local irreducible] Sphincs.digits
set_option maxHeartbeats 500000

theorem search_statement (headBytes : List U8) (message : CounterSearch.Node)
    (seed : Sphincs.Bytes) (layer tree leaf : Nat)
    (hprefix : headBytes.map (fun b => UInt8.ofBitVec b.bv) =
      seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf) (fuel start : Nat) :
    (CounterSearch.search headBytes message start fuel).map (fun (counter, ds) => (counter.bv, digitValues ds)) =
      (Sphincs.wotsCounter (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf (nativeNode message) fuel start).map
        (fun (n, ds) => (BitVec.ofNat 32 n, ds)) := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    let ds := Sphincs.digits (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf
      (nativeNode message) (Sphincs.bigEndian 4 start)
    have ha := accept_statement headBytes message (CounterSearch.counterWord start) seed layer tree leaf hprefix
    have hcounter : Sphincs.bigEndian 4 (CounterSearch.counterWord start).val = Sphincs.bigEndian 4 start :=
      AddressBridge.bigEndian_mod start 4 4 (by decide)
    simp only [hcounter] at ha
    change _ = (if ds.sum = Sphincs.targetSum then some ds else none) at ha
    rw [CounterSearch.search_succ,Sphincs.wotsCounter]
    simp only [Bind.bind,Pure.pure]
    by_cases hv : ds.sum = Sphincs.targetSum
    · simp only [ite_eq_left hv] at ha
      cases ht : CounterSearch.accept headBytes message (CounterSearch.counterWord start) with
      | none => simp [ht] at ha
      | some d =>
        simp only [ht,Option.map_some,Option.some.injEq] at ha
        change some ((CounterSearch.counterWord start).bv,digitValues d) =
          Option.map _ (if ds.sum = Sphincs.targetSum then some (start,ds) else _)
        rw [ite_eq_left hv,ha]
        rfl
    · simp only [ite_eq_right hv,Option.map_eq_none_iff] at ha
      rw [ha]
      change _ = Option.map _ (if ds.sum = Sphincs.targetSum then _ else _)
      rw [ite_eq_right hv]
      exact ih (start+1)

/-- Exhaustion and the first accepted counter agree at every Rust limit, including narrowing to 32 bits. -/
@[step] theorem find_encoding_statement_spec (address : CounterSearch.Address) (message : CounterSearch.Node)
    (limit : U64) (seed : Sphincs.Bytes) (layer tree leaf : Nat)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf) :
    lean_sphincs.wots.find_encoding address message limit ⦃ out =>
      out.1.map (fun (counter, ds) => (counter.bv, digitValues ds)) =
        (Sphincs.wotsCounter (m := Id) LeanVM.Semantics.keccakF1600 seed layer tree leaf
          (nativeNode message) limit.val 0).map (fun (n, ds) => (BitVec.ofNat 32 n, ds)) ∧
      out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (CounterSearch.find_encoding_spec address message limit)
  rintro ⟨result,next⟩ ⟨hout,hhead⟩
  rw [hout]
  exact ⟨search_statement _ _ _ _ _ _ hprefix _ _, hhead⟩

end RustCrypto.WotsEthlib

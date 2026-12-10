module
public import RustCrypto.Wots.Backend
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge
set_option maxHeartbeats 700000

theorem entry_with_backend (backend : ChainsContract)
    (address : Address) (reader : Slice U8) (message seed : Node) (layer tree leaf : Nat)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.recover_wots address reader (stepWord leaf) message ⦃ out =>
      out.1.map nativeNode = expectedLeaf reader.val seed layer tree leaf message ∧
      out.2.1.val.take 27 = address.val.take 27 ∧
      out.2.2.val = reader.val.drop (consumed reader.val seed layer tree leaf message) ⦄ := by
  unfold lean_sphincs.wots.recover_wots
  simp only [lean_sphincs.wots.WOTS_ENCODING, lean_sphincs.wots.WOTS_PUBLIC_KEY, lean_sphincs.wots.WOTS_CHAIN]
  rw [show 7#u32 = stepWord Sphincs.AddressType.encoding from rfl,
    show 1#u32 = stepWord Sphincs.AddressType.wotsPublicKey from rfl,
    show 0#u32 = stepWord Sphincs.AddressType.chain from rfl]
  step with typed_domain_spec address seed layer tree leaf Sphincs.AddressType.encoding hframe as ⟨enc, henc⟩
  have heframe := head_prefix enc seed layer tree leaf Sphincs.AddressType.encoding henc
  have h4 : (4#usize).val = 4 := rfl
  by_cases hshort : reader.val.length < 4
  · rw [RustParser.take_failure 4#usize reader hshort]
    simp only [Aeneas.Std.uncurry, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    have hn : ¬652 ≤ reader.val.length := by omega
    simp [expectedLeaf, consumed, hn, hshort, heframe, hframe]
  · have hread : (4#usize).val ≤ reader.val.length := by omega
    rw [RustParser.take_success 4#usize reader hread]
    simp only [Aeneas.Std.uncurry, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    have hcounter : RustParser.readPrefix 4#usize reader hread = counterBytes reader.val := by
      apply Aeneas.Std.Array.ext
      rw [counterBytes_val reader.val (by omega)]
      simp only [RustParser.readPrefix, Aeneas.Std.Array.from_val, h4]
    rw [hcounter]
    step with encode_counter_spec enc reader.val message seed layer tree leaf (by omega)
      (native_head enc seed layer tree leaf Sphincs.AddressType.encoding henc) as ⟨code, enc', hcode, henc'⟩
    have href : accepted code = encoding reader.val seed layer tree leaf message := hcode
    have hf' := head_prefix enc' seed layer tree leaf Sphincs.AddressType.encoding (henc'.trans henc)
    step with codeword_native_spec code as ⟨sourceWord, hword⟩
    rw [href] at hword
    let decoded := encoding reader.val seed layer tree leaf message
    have hleaf (hroom : 652 ≤ reader.val.length) : expectedLeaf reader.val seed layer tree leaf message =
        decoded.map (fun word => Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
          (Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf)
          (List.ofFn (endVector (reader.val.drop 4) word seed layer tree leaf)).flatten) := by
      rw [expectedLeaf,ite_eq_left hroom]
    cases sourceWord with
    | none =>
      cases hd : encoding reader.val seed layer tree leaf message with
      | some word => simp [hd] at hword
      | none =>
        simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        refine ⟨?_, hf'.trans hframe.symm, ?_⟩
        · by_cases hroom : 652 ≤ reader.val.length
          · rw [hleaf hroom]; simp [decoded,hd]
          · simp [expectedLeaf,hroom]
        · simp [consumed, hshort, hd, RustParser.readSuffix]
    | some digits =>
      cases hd : encoding reader.val seed layer tree leaf message with
      | none => simp [hd] at hword
      | some word =>
        have hvalues : digits.val.map UScalar.val = word := by simpa [hd] using hword
        have hrel := digit_relation_of_values digits word hvalues
        step with typed_domain_spec enc' seed layer tree leaf Sphincs.AddressType.wotsPublicKey hf' as ⟨pk, hpk⟩
        step with RustCrypto.accumulator_spec pk as ⟨ends,hends⟩
        step with typed_domain_spec pk seed layer tree leaf Sphincs.AddressType.chain
          (head_prefix pk seed layer tree leaf Sphincs.AddressType.wotsPublicKey hpk) as ⟨a,ha⟩
        have hc : a.val.take 32 = chainHead seed layer tree leaf := by
          have h := congrArg (List.take 32) ha
          simpa [chainHead, List.take_take] using h
        step with backend a (RustParser.readSuffix 4#usize reader) ends digits word seed layer tree leaf hrel hc
          as ⟨status, a', rest, data, hstatus, hframe', hrest, hdata⟩
        have hprefix : a'.val.take 27 = address.val.take 27 := by
          have h := congrArg (List.take 27) hframe'
          simpa [List.take_take, hframe, head_prefix a seed layer tree leaf Sphincs.AddressType.chain ha] using h
        have hlen : (RustParser.readSuffix 4#usize reader).val.length = reader.val.length-4 := by
          simp [RustParser.readSuffix]
        have hcons : rest.val = reader.val.drop (consumed reader.val seed layer tree leaf message) := by
          rw [hrest]
          simp [consumed,hshort,hd,RustParser.readSuffix,List.drop_drop]
        by_cases hroom : 652 ≤ reader.val.length
        · have hfull : 648 ≤ (RustParser.readSuffix 4#usize reader).val.length := by omega
          rw [ite_eq_left hfull] at hstatus
          rw [hstatus]
          simp only [alloy_primitives.utils.Keccak256.finalize]
          step with RustCrypto.truncate_spec (RustCrypto.digest data) as ⟨node, hn⟩
          refine ⟨?_, hprefix, hcons⟩
          rw [hleaf hroom]
          simp only [decoded,hd,Option.map_some]
          apply congrArg some
          apply hash_leaf data node seed layer tree leaf _ hn
          rw [hdata hfull, hends, native_head pk seed layer tree leaf Sphincs.AddressType.wotsPublicKey hpk]
          simp only [RustParser.readSuffix, Slice.from_val, h4]
        · have hfail : ¬648 ≤ (RustParser.readSuffix 4#usize reader).val.length := by omega
          rw [ite_eq_right hfail] at hstatus
          rw [hstatus]
          simp only [bind_ok, core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
          exact ⟨by simp [expectedLeaf,hroom], hprefix, hcons⟩
/-- A complete WOTS field refines the release byte decoder. On success, exactly 652 bytes are consumed. -/
theorem entry_full_with_backend (backend : ChainsContract) (address : Address) (reader : Slice U8)
    (message seed : Node) (layer tree leaf : Nat) (hframe : address.val.take 27 = treePrefix seed layer tree)
    (hroom : 652 ≤ reader.val.length) :
    lean_sphincs.wots.recover_wots address reader (stepWord leaf) message ⦃ out =>
      out.1.map nativeNode = Sphincs.wotsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) layer tree leaf (nativeNode message) ((reader.val.take 652).map fun b => UInt8.ofBitVec b.bv) ∧
      out.2.1.val.take 27 = address.val.take 27 ∧ (out.1.isSome = true → out.2.2.val = reader.val.drop 652) ⦄ := by
  apply WP.spec_mono (entry_with_backend backend address reader message seed layer tree leaf hframe)
  rintro out ⟨hv,hf,hr⟩
  refine ⟨hv.trans (expectedLeaf_full _ _ _ _ _ _ hroom),hf,?_⟩
  intro hs
  have henc : (encoding reader.val seed layer tree leaf message).isNone = false := by
    rw [expectedLeaf,ite_eq_left hroom] at hv
    cases he : encoding reader.val seed layer tree leaf message with
    | none =>
      rw [he] at hv
      cases h : out.1 <;> simp [h] at hs hv
    | some => rfl
  rw [hr,consumed,ite_eq_right (by omega),henc]
  simp only [Bool.false_eq_true,ite_false,Nat.min_eq_left (by omega : 36 ≤ (reader.val.length-4)/18)]

end RustCrypto.WotsRecover

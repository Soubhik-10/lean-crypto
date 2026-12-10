module
public import RustCrypto.Wots.Avx2.RoundBody
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem recover_window_statement_spec (address : Address) (addresses : Aeneas.Std.Array Address 4#usize)
    (original : Aeneas.Std.Array Node 16#usize) (digits : WotsRecover.Digits)
    (word : Sphincs.Encoding) (offset width : Usize)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hoffset : offset.val < 72) (hw : width.val ≤ 16) (hroom : offset.val+width.val ≤ 72) (hdigits : WotsRecover.digitRelation digits word)
    (hframe : chainFrame address seed layer tree leaf)
    (hframes : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_window address addresses digits offset width original ⦃ out =>
      chainFrame out.2.1 seed layer tree leaf ∧
      (∀ j < 4, chainFrame (out.2.2[j]!) seed layer tree leaf) ∧
      ∀ (j : Nat) (hj : j < width.val), nativeNode (out.1[j]!) = Sphincs.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf
        ⟨offset.val+j,by change offset.val+j < 72; omega⟩ (word ⟨offset.val+j, by change offset.val+j < 72; omega⟩) (nativeNode (original[j]!)) ⦄ := by
  classical
  unfold lean_sphincs.wots.recover_window lean_sphincs.wots.recover_window_loop0
  apply loop.spec_decr_nat
    (fun state : Address × Aeneas.Std.Array Address 4#usize × Aeneas.Std.Array Node 16#usize × U8 => 3-state.2.2.2.val)
    (fun state => state.2.2.2.val ≤ 3 ∧ chainFrame state.1 seed layer tree leaf ∧
      (∀ j < 4, chainFrame (state.2.1[j]!) seed layer tree leaf) ∧
      ∀ (j : Nat) (hj : j < width.val), nativeNode (state.2.2.1[j]!) = progress seed layer tree leaf word
        ⟨offset.val+j,by change offset.val+j < 72; omega⟩ (nativeNode (original[j]!)) state.2.2.2.val)
  · rintro ⟨currentAddress,currentAddresses,currentNodes,currentStep⟩ ⟨hbound,hcurrentFrame,hcurrentFrames,hvalues⟩
    dsimp only at hbound hcurrentFrame hcurrentFrames hvalues
    dsimp only
    by_cases hrun : currentStep.val < 3
    · apply WP.spec_mono (round_body_spec currentAddress currentAddresses currentNodes digits offset width currentStep seed layer tree leaf
        hrun hoffset hw hroom hcurrentFrame hcurrentFrames)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextAddresses,nextNodes,nextStep⟩
        rcases hresult with ⟨hnext,hnextFrame,hnextFrames,hnextValues⟩
        dsimp only
        refine ⟨⟨by omega,hnextFrame,hnextFrames,?_⟩,by omega⟩
        intro j hj
        let chain : Sphincs.ChainIndex := ⟨offset.val+j,by change offset.val+j < 72; omega⟩
        have hd := hdigits chain
        dsimp only [chain] at hd
        rw [hnextValues j hj,hvalues j hj,hnext,progress]
        simp only [eligible,hd]
    · have hstep : currentStep.val = 3 := by omega
      have hstop : ¬currentStep < lean_sphincs.params.CHAIN_END := by
        simp only [lean_sphincs.params.CHAIN_END]
        scalar_tac
      simp only [lean_sphincs.wots.recover_window_loop0.body,ite_eq_right hstop,WP.spec_ok]
      refine ⟨hcurrentFrame,hcurrentFrames,?_⟩
      intro j hj
      rw [hvalues j hj,hstep,progress_end]
  · refine ⟨by scalar_tac,hframe,hframes,?_⟩
    intro j hj
    rfl

end RustCrypto.WotsAvx2

module
public import RustCrypto.Wots.Avx2.ScanInvariant
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem scan_loop_spec (original nodes : Aeneas.Std.Array Node 16#usize)
    (addresses : Aeneas.Std.Array Address 4#usize) (digits : WotsRecover.Digits) (offset width : Usize) (step : U8)
    (chains : Aeneas.Std.Array Usize 4#usize) (count scanned : Usize)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (hoffset : offset.val < 72) (hw : width.val ≤ 16) (hroom : offset.val+width.val ≤ 72) (hsc : scanned.val ≤ width.val)
    (hinv : scanInvariant original nodes digits offset step chains count scanned seed layer tree leaf)
    (hframes : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_window_loop0_loop0 addresses digits offset width nodes step chains count scanned ⦃ out =>
      scanInvariant original out.2.1 digits offset step out.2.2.1 out.2.2.2 width seed layer tree leaf ∧
      (∀ j < 4, chainFrame (out.1[j]!) seed layer tree leaf) ⦄ := by
  unfold lean_sphincs.wots.recover_window_loop0_loop0
  apply loop.spec_decr_nat
    (fun state : Aeneas.Std.Array Address 4#usize × Aeneas.Std.Array Node 16#usize ×
        Aeneas.Std.Array Usize 4#usize × Usize × Usize => width.val-state.2.2.2.2.val)
    (fun state => state.2.2.2.2.val ≤ width.val ∧ scanInvariant original state.2.1 digits offset step state.2.2.1 state.2.2.2.1 state.2.2.2.2 seed layer tree leaf ∧
      ∀ j < 4, chainFrame (state.1[j]!) seed layer tree leaf)
  · rintro ⟨currentAddresses,currentNodes,currentChains,currentCount,currentScanned⟩ ⟨hscannedBound,hcurrent,hcurrentFrames⟩
    dsimp only at hscannedBound hcurrent hcurrentFrames
    dsimp only
    by_cases hrun : currentScanned.val < width.val
    · apply WP.spec_mono (scan_body_spec currentAddresses currentNodes digits offset width step currentChains currentCount
        currentScanned seed layer tree leaf hrun hw hroom hcurrent.2.1 hoffset hcurrent.2.2.1 hcurrentFrames)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddresses,nextNodes,nextChains,nextCount,nextScanned⟩
        rcases hresult with ⟨hnext,hnextFrames,heffect⟩
        dsimp only
        refine ⟨⟨by omega, ?_,hnextFrames⟩,by omega⟩
        exact scan_invariant_next original currentNodes nextNodes digits offset step currentChains nextChains
          currentCount currentScanned nextCount nextScanned seed layer tree leaf (by omega) hcurrent hnext heffect
    · have hbound := hcurrent.1
      have hvalue : currentScanned.val = width.val := by omega
      have hscanned : currentScanned = width := by
        apply UScalar.eq_of_val_eq
        exact hvalue
      have hstop : ¬currentScanned < width := by scalar_tac
      simp only [lean_sphincs.wots.recover_window_loop0_loop0.body,ite_eq_right hstop,WP.spec_ok]
      exact ⟨by simpa only [hscanned] using hcurrent,hcurrentFrames⟩
  · exact ⟨hsc,hinv,hframes⟩

theorem initial_scan_invariant (nodes : Aeneas.Std.Array Node 16#usize) (digits : WotsRecover.Digits)
    (offset : Usize) (step : U8) (chains : Aeneas.Std.Array Usize 4#usize)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hchains : ∀ j < 4, (chains[j]!).val < 16) :
    scanInvariant nodes nodes digits offset step chains 0#usize 0#usize seed layer tree leaf := by
  refine ⟨by decide,by decide,hchains,?_,queue_distinct_zero chains,?_⟩
  · intro j hj
    exact False.elim (queued_zero chains j hj)
  · intro j hj
    unfold scanValue
    simp only [show (0#usize).val = 0 from rfl,Nat.not_lt_zero,false_and,ite_false]

end RustCrypto.WotsAvx2

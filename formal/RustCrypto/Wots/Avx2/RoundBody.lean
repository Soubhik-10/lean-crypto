module
public import RustCrypto.Wots.Avx2.ScanLoop
public import RustCrypto.Wots.Avx2.TailLoop
public import RustCrypto.Wots.Avx2.RoundValue
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem round_body_spec (address : Address) (addresses : Aeneas.Std.Array Address 4#usize)
    (nodes : Aeneas.Std.Array Node 16#usize) (digits : WotsRecover.Digits) (offset width : Usize) (step : U8)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hstep : step.val < 3) (hoffset : offset.val < 72) (hw : width.val ≤ 16) (hroom : offset.val+width.val ≤ 72)
    (hframe : chainFrame address seed layer tree leaf)
    (hframes : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_window_loop0.body digits offset width address addresses nodes step ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextAddresses,nextNodes,nextStep) =>
          nextStep.val = step.val+1 ∧ chainFrame nextAddress seed layer tree leaf ∧
          (∀ j < 4, chainFrame (nextAddresses[j]!) seed layer tree leaf) ∧
          ∀ j < width.val, nativeNode (nextNodes[j]!) =
            if eligible digits offset step j then chainHash seed layer tree leaf (offset.val+j) step.val (nativeNode (nodes[j]!))
            else nativeNode (nodes[j]!) ⦄ := by
  classical
  unfold lean_sphincs.wots.recover_window_loop0.body
  have hrun : step < lean_sphincs.params.CHAIN_END := by
    simp only [lean_sphincs.params.CHAIN_END]
    scalar_tac
  simp only [ite_eq_left hrun]
  let chains : Aeneas.Std.Array Usize 4#usize := Aeneas.Std.Array.repeat 4#usize 0#usize
  have hchains : ∀ j < 4, (chains[j]!).val < 16 := by
    intro j hj
    have hz : chains[j]! = 0#usize := by
      simp only [chains,Aeneas.Std.Array.getElem!_Nat_eq,Aeneas.Std.Array.repeat_val]
      change (List.replicate 4 (0#usize))[j]! = 0#usize
      rw [getElem!_pos _ j (by simpa only [List.length_replicate] using hj)]
      exact List.getElem_replicate (by simpa only [List.length_replicate] using hj)
    rw [hz]
    decide
  have hinitial := initial_scan_invariant nodes digits offset step chains seed layer tree leaf hchains
  step with scan_loop_spec nodes nodes addresses digits offset width step chains 0#usize 0#usize seed layer tree leaf hoffset hw hroom (by simp) hinitial hframes
    as ⟨nextAddresses,scannedNodes,nextChains,count,hscanned,hscanFrames⟩
  step with tail_zero_spec scannedNodes address offset step nextChains count seed layer tree leaf
    (by have hb := hscanned.2.1; omega) hoffset hscanned.2.2.1 hscanned.2.2.2.2.1 hframe
    as ⟨nextAddress,nextNodes,hnextFrame,hnextValues⟩
  step as ⟨nextStep,hnextStep⟩
  refine ⟨hnextStep,hnextFrame,hscanFrames,?_⟩
  exact scan_tail_values nodes scannedNodes nextNodes digits offset width step nextChains count seed layer tree leaf hw hscanned hnextValues

end RustCrypto.WotsAvx2

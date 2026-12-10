module
public import RustCrypto.Wots.Avx2.TailBody
public import RustCrypto.Wots.Avx2.ScanInvariant
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem tail_loop_spec (original nodes : Aeneas.Std.Array Node 36#usize) (address : Address)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (count tail : Usize)
    (seed : Node) (layer tree leaf : Nat) (expected : Fin 36 → Sphincs.Bytes)
    (htail : tail.val ≤ count.val) (hcount : count.val ≤ width.val)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36) (hdistinct : queueDistinct chains count.val)
    (hframe : chainFrame address seed layer tree leaf)
    (hp : Pending seed layer tree leaf chains steps count.val original expected)
    (hvalues : ∀ (j : Nat) (hj : j < 36), nativeNode (nodes[j]!) =
      if queued chains tail.val j then expected ⟨j,hj⟩
      else nativeNode (original[j]!)) :
    lean_sphincs.wots.recover_window_loop0_loop1 address nodes chains steps count tail ⦃ out =>
      chainFrame out.1 seed layer tree leaf ∧
      ∀ (j : Nat) (hj : j < 36), nativeNode (out.2[j]!) =
        if queued chains count.val j then expected ⟨j,hj⟩
        else nativeNode (original[j]!) ⦄ := by
  classical
  unfold lean_sphincs.wots.recover_window_loop0_loop1
  apply loop.spec_decr_nat
    (fun state : Address × Aeneas.Std.Array Node 36#usize × Usize => count.val-state.2.2.val)
    (fun state => state.2.2.val ≤ count.val ∧ chainFrame state.1 seed layer tree leaf ∧
      ∀ (j : Nat) (hj : j < 36), nativeNode (state.2.1[j]!) =
        if queued chains state.2.2.val j then expected ⟨j,hj⟩
        else nativeNode (original[j]!))
  · rintro ⟨currentAddress,currentNodes,currentTail⟩ ⟨hbound,hcurrentFrame,hcurrentValues⟩
    dsimp only at hbound hcurrentFrame hcurrentValues
    dsimp only
    by_cases hrun : currentTail.val < count.val
    · apply WP.spec_mono (tail_body_spec currentAddress currentNodes chains steps count currentTail seed layer tree leaf
        hrun hcount hchains hcurrentFrame)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextNodes,nextTail⟩
        rcases hresult with ⟨hnext,hnextFrame,root,hnodes,hroot⟩
        dsimp only
        refine ⟨⟨by omega,hnextFrame,?_⟩,by omega⟩
        have hselected : (chains[currentTail.val]!).val < 36 := hchains currentTail.val (by omega)
        have hfuture := not_queued_future chains count.val currentTail.val currentTail.val (by omega) hrun hdistinct
        have hinput : nativeNode (currentNodes[(chains[currentTail.val]!).val]!) =
            nativeNode (original[(chains[currentTail.val]!).val]!) := by
          simpa only [ite_eq_right hfuture] using hcurrentValues (chains[currentTail.val]!).val hselected
        rw [hinput] at hroot
        rw [hp.pending currentTail.val hrun ⟨_,hselected⟩ rfl] at hroot
        intro j hj
        rw [hnodes,native_set_read _ _ _ j hj,hnext]
        have hqueued := queued_succ chains currentTail.val j (by omega)
        by_cases heq : j = (chains[currentTail.val]!).val
        · have hnew : queued chains (currentTail.val+1) j := hqueued.mpr (Or.inr heq)
          simp only [ite_eq_left heq,ite_eq_left hnew]
          subst j
          exact hroot
        · have hnew : queued chains (currentTail.val+1) j ↔ queued chains currentTail.val j := by
            rw [hqueued]
            exact or_iff_left heq
          simp only [ite_eq_right heq,hnew]
          exact hcurrentValues j hj
    · have heq : currentTail.val = count.val := by omega
      have hstop : ¬currentTail < count := by scalar_tac
      simp only [lean_sphincs.wots.recover_window_loop0_loop1.body,ite_eq_right hstop,WP.spec_ok]
      exact ⟨hcurrentFrame,by simpa only [heq] using hcurrentValues⟩
  · exact ⟨htail,hframe,hvalues⟩

@[step] theorem tail_zero_spec (nodes : Aeneas.Std.Array Node 36#usize) (address : Address)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (count : Usize)
    (seed : Node) (layer tree leaf : Nat) (expected : Fin 36 → Sphincs.Bytes)
    (hcount : count.val ≤ width.val) (hchains : ∀ j < width.val, (chains[j]!).val < 36)
    (hdistinct : queueDistinct chains count.val) (hframe : chainFrame address seed layer tree leaf)
    (hp : Pending seed layer tree leaf chains steps count.val nodes expected) :
    lean_sphincs.wots.recover_window_loop0_loop1 address nodes chains steps count 0#usize ⦃ out =>
      chainFrame out.1 seed layer tree leaf ∧ ∀ i : Fin 36, nativeNode (out.2[i.val]!) = expected i ⦄ := by
  apply WP.spec_mono (tail_loop_spec nodes nodes address chains steps count 0#usize seed layer tree leaf expected
    (by scalar_tac) hcount hchains hdistinct hframe hp (by intro j hj; simp [queued_zero]))
  intro out h
  refine ⟨h.1,?_⟩
  intro i
  rw [h.2 i.val i.isLt]
  split
  · rfl
  · exact hp.settled i (by assumption)

theorem tail_loops_eq (address : Address) (nodes : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (count tail : Usize) :
    lean_sphincs.wots.recover_window_loop0_loop2 address nodes chains steps count tail =
      lean_sphincs.wots.recover_window_loop0_loop1 address nodes chains steps count tail := by rfl

end RustCrypto.WotsAvx2

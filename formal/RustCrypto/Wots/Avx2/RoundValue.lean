module
public import RustCrypto.Wots.Avx2.ScanLoop
public import RustCrypto.Wots.Avx2.TailLoop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)

theorem view_next (seed : Node) (layer tree leaf : Nat) (word : List Nat)
    (initial : Fin 36 → Sphincs.Bytes) (step : Nat) :
    view seed layer tree leaf word initial step 36 = view seed layer tree leaf word initial (step+1) 0 := by
  funext i
  simp only [view,ite_eq_left i.isLt,Nat.not_lt_zero,ite_false]

theorem retain_round {seed layer tree leaf word initial step addresses values chains steps count carry}
    (state : ScanState seed layer tree leaf word initial step 36 addresses values chains steps count carry)
    (hc : carry = true) :
    ScanState seed layer tree leaf word initial (step+1) 0 addresses values chains steps count carry := by
  refine ⟨state.frames,state.indices,queue_advance state.queue hc,?_⟩
  rw [←view_next]
  exact state.values_ok

theorem flush_round {seed layer tree leaf word initial step addresses values chains steps count carry}
    (state : ScanState seed layer tree leaf word initial step 36 addresses values chains steps count carry)
    (next : Aeneas.Std.Array Node 36#usize) (hn : ∀ i : Fin 36, nativeNode (next[i.val]!) =
      view seed layer tree leaf word initial step 36 i) :
    ScanState seed layer tree leaf word initial (step+1) 0 addresses next chains steps 0 carry := by
  refine ⟨state.frames,state.indices,empty_state _ _ _ _ _ _
    (fun hc => Nat.le_trans (state.queue.ready hc) (rank_step _ _ _)),?_⟩
  rw [←view_next]
  exact ⟨fun i _ => hn i,fun _ hl => False.elim (Nat.not_lt_zero _ hl)⟩

end RustCrypto.WotsAvx2

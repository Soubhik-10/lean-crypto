module
public import RustCrypto.Wots.Avx2.ScanBody
public import RustCrypto.Wots.Avx2.ScanInvariant
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 500000

structure ScanState (seed : Node) (layer tree leaf : Nat) (word : List Nat)
    (initial : Fin 36 → Sphincs.Bytes) (step cursor : Nat) (addresses : Aeneas.Std.Array Address width)
    (values : Aeneas.Std.Array Node 36#usize) (chains : Aeneas.Std.Array Usize width)
    (steps : Aeneas.Std.Array U8 width) (count : Nat) (carry : Bool) : Prop where
  frames : ∀ j < width.val, chainFrame (addresses[j]!) seed layer tree leaf
  indices : ∀ j < width.val, (chains[j]!).val < 36
  queue : QueueState word step cursor chains steps count carry
  values_ok : Pending seed layer tree leaf chains steps count values (view seed layer tree leaf word initial step cursor)

@[step] theorem scan_loop_spec (seed : Node) (layer tree leaf : Nat) (word : List Nat)
    (initial : Fin 36 → Sphincs.Bytes) (digits : WotsRecover.Digits) (hd : WotsRecover.digitRelation digits word)
    (step : U8) (addresses : Aeneas.Std.Array Address width) (values : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (carry : Bool) (count : Usize)
    (hs : ScanState seed layer tree leaf word initial step.val 0 addresses values chains steps count.val carry) :
    lean_sphincs.wots.recover_window_loop0_loop0 addresses digits values chains steps carry count step 0#usize ⦃ out =>
      ScanState seed layer tree leaf word initial step.val 36 out.1 out.2.1 out.2.2.1 out.2.2.2.1
        out.2.2.2.2.2.val out.2.2.2.2.1 ⦄ := by
  unfold lean_sphincs.wots.recover_window_loop0_loop0
  apply loop.spec_decr_nat
    (fun s : _ × _ × _ × _ × Bool × Usize × Usize => 36-s.2.2.2.2.2.2.val)
    (fun s => s.2.2.2.2.2.2.val ≤ 36 ∧ ScanState seed layer tree leaf word initial step.val
      s.2.2.2.2.2.2.val s.1 s.2.1 s.2.2.1 s.2.2.2.1 s.2.2.2.2.2.1.val s.2.2.2.2.1)
  · rintro ⟨a,v,cs,st,c,n,index⟩ ⟨hi,state⟩
    dsimp only at hi state
    by_cases hb : index.val < 36
    · apply WP.spec_mono (scan_body_spec a v digits step cs st c n index seed layer tree leaf hb state.queue.bound
        state.indices state.frames)
      intro out hout
      cases out with
      | done _ => exact False.elim hout
      | cont tuple =>
        rcases tuple with ⟨a',v',cs',st',c',n',j⟩
        obtain ⟨hj,hframes,h⟩ := hout
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        rw [hj]
        let i : Fin 36 := ⟨index.val,hb⟩
        have hdig : (digits[index.val]!).val = word.getD index.val 0 := hd i
        rw [hdig] at h
        by_cases he : word.getD index.val 0 ≤ step.val
        · rw [ite_eq_left he] at h
          obtain ⟨rfl,rfl,h⟩ := h
          have indices := append_bounded cs n index state.queue.bound hb state.indices
          have next := pending_append hb state.queue.bound state.values_ok state.queue.fresh
            (view seed layer tree leaf word initial step.val (index.val+1))
            (fun k hk => view_other seed layer tree leaf word initial step.val index.val k hk)
            (view_active seed layer tree leaf word initial step.val i he)
          by_cases flush : n.val+1 = width.val
          · rw [ite_eq_left flush] at h
            obtain ⟨hn,rfl,hashes,hsc,hh⟩ := h
            rw [hn]
            exact ⟨hframes,indices,empty_state _ _ _ _ _ _ (fun _ => next_ready state.queue hb he flush),
              dropped_pending next v' hashes hsc flush indices hh⟩
          · rw [ite_eq_right flush] at h
            obtain ⟨hn,rfl,rfl⟩ := h
            rw [hn]
            have bound := state.queue.bound
            exact ⟨hframes,indices,enqueue_state step rfl state.queue hb he (by omega),next⟩
        · rw [ite_eq_right he] at h
          obtain ⟨rfl,rfl,rfl,rfl,rfl⟩ := h
          refine ⟨hframes,state.indices,state.queue.skip he,?_⟩
          have hv : view seed layer tree leaf word initial step.val (index.val+1) =
              view seed layer tree leaf word initial step.val index.val :=
            funext fun j => view_inactive seed layer tree leaf word initial step.val index.val j he
          rw [hv]
          exact state.values_ok
    · have eq : index.val = 36 := by omega
      have stop : ¬index < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      simpa only [lean_sphincs.wots.recover_window_loop0_loop0.body,ite_eq_right stop,WP.spec_ok,←eq] using state
  · exact ⟨Nat.zero_le _,hs⟩

end RustCrypto.WotsAvx2

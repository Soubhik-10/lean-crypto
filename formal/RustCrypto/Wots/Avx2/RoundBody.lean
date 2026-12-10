module
public import RustCrypto.Wots.Avx2.RoundValue
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 500000

@[step] theorem round_body_spec (seed : Node) (layer tree leaf : Nat) (word : List Nat)
    (initial : Fin 36 → Sphincs.Bytes) (digits : WotsRecover.Digits) (hd : WotsRecover.digitRelation digits word)
    (phase : U8) (a : Address) (aa : Aeneas.Std.Array Address width) (nodes : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (carry : Bool) (count : Usize)
    (hs : ScanState seed layer tree leaf word initial phase.val 0 aa nodes chains steps count.val carry)
    (hf : chainFrame a seed layer tree leaf) (hb : phase.val < 15) :
    lean_sphincs.wots.recover_window_loop0.body digits a aa nodes chains steps carry count phase ⦃ out =>
      match out with
      | .done _ => False
      | .cont (na,naa,nv,nc,ns,flag,num,p) =>
          p.val = phase.val+1 ∧ chainFrame na seed layer tree leaf ∧
          ScanState seed layer tree leaf word initial p.val 0 naa nv nc ns num.val flag ∧
          (p.val = 15 → num.val = 0) ⦄ := by
  unfold lean_sphincs.wots.recover_window_loop0.body
  have active : phase < lean_sphincs.params.CHAIN_END := by simp only [lean_sphincs.params.CHAIN_END]; scalar_tac
  simp only [ite_eq_left active]
  step with scan_loop_spec seed layer tree leaf word initial digits hd phase aa nodes chains steps carry count hs
    as ⟨addresses,values,cs,st,c,n,scan⟩
  have tail := tail_zero_spec values a cs st n seed layer tree leaf _ (Nat.le_of_lt scan.queue.bound)
    scan.indices scan.queue.distinct hf scan.values_ok
  cases hc : c with
  | false =>
    simp only [ite_false,Bool.false_eq_true,tail_loops_eq]
    step with tail as ⟨a',v',frame,settled⟩
    step as ⟨p,hp⟩
    refine ⟨hp,frame,?_,fun _ => rfl⟩
    rw [hp]
    simpa only [hc,show (0#usize).val = 0 from rfl] using flush_round scan v' settled
  | true =>
    simp only [ite_true]
    step as ⟨p,hp⟩
    by_cases endRound : p = lean_sphincs.params.CHAIN_END
    · simp only [ite_eq_left endRound]
      step with tail as ⟨a',v',frame,settled⟩
      step as ⟨p',hp'⟩
      refine ⟨hp',frame,?_,fun _ => rfl⟩
      rw [hp']
      simpa only [hc,show (0#usize).val = 0 from rfl] using flush_round scan v' settled
    · simp only [ite_eq_right endRound,WP.spec_ok]
      refine ⟨hp,hf,?_,?_⟩
      · rw [hp]
        simpa only [hc] using retain_round scan hc
      · intro h
        exact False.elim (endRound (UScalar.eq_of_val_eq (by simpa only [lean_sphincs.params.CHAIN_END,show (15#u8).val = 15 from rfl] using h)))

end RustCrypto.WotsAvx2

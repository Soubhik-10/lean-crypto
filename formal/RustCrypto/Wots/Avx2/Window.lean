module
public import RustCrypto.Wots.Avx2.RoundBody
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 500000

/-- The release applies exactly the remaining chain steps to each of the 36 supplied nodes. -/
@[step] theorem recover_window_statement_spec (a : Address) (aa : Aeneas.Std.Array Address width)
    (digits : WotsRecover.Digits) (nodes : Aeneas.Std.Array Node 36#usize) (word : List Nat)
    (seed : Node) (layer tree leaf : Nat) (hd : WotsRecover.digitRelation digits word)
    (hf : chainFrame a seed layer tree leaf) (ha : ∀ j < width.val, chainFrame (aa[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_window a aa digits nodes ⦃ out =>
      chainFrame out.2.1 seed layer tree leaf ∧ ∀ i : Fin 36, nativeNode (out.1[i.val]!) =
        Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf i.val
          (nativeNode (nodes[i.val]!)) (word.getD i.val 0) 15 ⦄ := by
  let initial := fun i : Fin 36 => nativeNode (nodes[i.val]!)
  unfold lean_sphincs.wots.recover_window lean_sphincs.wots.recover_window_loop0
  apply loop.spec_decr_nat
    (fun t : Address × _ × _ × _ × _ × Bool × Usize × U8 => 15-t.2.2.2.2.2.2.2.val)
    (fun t => t.2.2.2.2.2.2.2.val ≤ 15 ∧ (t.2.2.2.2.2.2.2.val = 15 → t.2.2.2.2.2.2.1.val = 0) ∧
      chainFrame t.1 seed layer tree leaf ∧ ScanState seed layer tree leaf word initial t.2.2.2.2.2.2.2.val
        0 t.2.1 t.2.2.1 t.2.2.2.1 t.2.2.2.2.1 t.2.2.2.2.2.2.1.val t.2.2.2.2.2.1)
  · rintro ⟨addr,addrs,vs,cs,st,c,n,p⟩ ⟨hb,hend,frame,state⟩
    dsimp only at hb hend frame state
    by_cases hr : p.val < 15
    · apply WP.spec_mono (round_body_spec seed layer tree leaf word initial digits hd p addr addrs vs cs st c n
        state frame hr)
      intro out ho
      cases out with
      | done _ => exact False.elim ho
      | cont t =>
        rcases t with ⟨a',aa',v',cs',st',c',n',p'⟩
        obtain ⟨hp,hf',hs',hend'⟩ := ho
        dsimp only
        exact ⟨⟨by omega,hend',hf',hs'⟩,by omega⟩
    · have doneStep : p.val = 15 := by omega
      have stop : ¬p < lean_sphincs.params.CHAIN_END := by simp only [lean_sphincs.params.CHAIN_END]; scalar_tac
      simp only [lean_sphincs.wots.recover_window_loop0.body,ite_eq_right stop,WP.spec_ok]
      refine ⟨frame,?_⟩
      intro i
      have h := state.values_ok.settled i (by rw [hend doneStep]; exact queued_zero _ _)
      simpa only [view,doneStep,Nat.not_lt_zero,ite_false,progress_end,initial] using h
  · dsimp only
    refine ⟨by decide,by decide,hf,ha,?_,empty_state _ _ _ _ _ _ (by intro hc; contradiction),?_⟩
    · intro j hj
      change ((Aeneas.Std.Array.repeat width 0#usize)[j]!).val < 36
      have hb : j < (List.replicate width.val 0#usize).length := by simpa using hj
      rw [Aeneas.Std.Array.getElem!_Nat_eq,Aeneas.Std.Array.repeat_val,getElem!_pos _ j hb,List.getElem_replicate]
      decide
    · constructor
      · intro i _
        rfl
      · intro j hj
        exact False.elim (Nat.not_lt_zero _ hj)

end RustCrypto.WotsAvx2

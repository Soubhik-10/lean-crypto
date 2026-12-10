module
public import RustCrypto.Wots.Avx2.ScanValue
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.BatchNodes (width)

theorem QueueState.skip {word step scanned chains steps count carry}
    (q : QueueState word step scanned chains steps count carry) (h : ¬word.getD scanned 0 ≤ step) :
    QueueState word step (scanned+1) chains steps count carry := by
  refine ⟨q.bound,q.distinct,q.ready,?_,?_⟩
  · simpa only [rank,ite_eq_right h,Nat.add_zero] using q.beforeFirst
  · intro l hl
    obtain ⟨hi,he,hs,hp⟩ := q.event l hl
    refine ⟨hi,he,?_,?_⟩
    · rcases hs with ⟨h1,h2⟩ | h
      · exact Or.inl ⟨h1,by omega⟩
      · exact Or.inr h
    · simpa only [position,rank,ite_eq_right h,Nat.add_zero] using hp

theorem queue_appended_events {word : List Nat} {step : Nat} {index count : Usize} {carry chains steps}
    (phase : U8) (hphase : phase.val = step) (q : QueueState word step index.val chains steps count.val carry)
    (hi : index.val < 36) (he : word.getD index.val 0 ≤ step) (l : Nat) (hl : l < count.val+1) :
    let i := ((chains.set count index)[l]!).val
    let s := ((steps.set count phase)[l]!).val
    i < 36 ∧ word.getD i 0 ≤ s ∧ (s = step ∧ i < index.val+1 ∨ s+1 = step ∧ width.val ≤ rank word s 36) ∧
      position word s i + (count.val+1) = position word step (index.val+1) + l := by
  have hwidth : l < width.val := by have := q.bound; omega
  rw [BatchNodes.array_set_read _ _ _ _ hwidth,BatchNodes.array_set_read _ _ _ _ hwidth]
  by_cases h : l = count.val
  · simp only [ite_eq_left h,hphase]
    exact ⟨hi,he,Or.inl ⟨trivial,by omega⟩,by simp only [position,rank,ite_eq_left he]; omega⟩
  · simp only [ite_eq_right h]
    obtain ⟨hb,ha,hs,hp⟩ := q.event l (by omega)
    refine ⟨hb,ha,?_,?_⟩
    · rcases hs with ⟨h1,h2⟩ | hc
      · exact Or.inl ⟨h1,by omega⟩
      · exact Or.inr hc
    · simp only [position,rank,ite_eq_left he] at *
      omega

theorem queue_advance {word step chains steps count carry}
    (q : QueueState word step 36 chains steps count carry) (hc : carry = true) :
    QueueState word (step+1) 0 chains steps count carry := by
  have w := q.ready hc
  refine ⟨q.bound,q.distinct,fun _ => Nat.le_trans w (rank_step word step 36),?_,?_⟩
  · intro h
    simp [hc] at h
  · intro l hl
    obtain ⟨hb,ha,hstep,hpos⟩ := q.event l hl
    rcases hstep with ⟨hcur,_⟩ | ⟨hprev,hwide⟩
    · refine ⟨hb,ha,Or.inr ⟨by omega,by simpa only [hcur] using w⟩,?_⟩
      simpa only [position,base,rank,Nat.add_zero] using hpos
    · let s := (steps[l]!).val
      let i := (chains[l]!).val
      change s+1 = step at hprev
      subst step
      have hle := rank_index word s i 36 (by omega)
      have hcount := q.bound
      change position word s i + count = position word (s+1) 36 + l at hpos
      simp only [position,base] at hpos
      omega

def view (seed : WotsChain.Node) (layer tree leaf : Nat) (word : List Nat) (initial : Fin 36 → Sphincs.Bytes)
    (step scanned : Nat) (i : Fin 36) :=
  progress seed layer tree leaf word i (initial i) (if i.val < scanned then step+1 else step)

theorem view_other (seed : WotsChain.Node) (layer tree leaf : Nat) (word : List Nat) (initial : Fin 36 → Sphincs.Bytes)
    (step scanned : Nat) (i : Fin 36) (h : i.val ≠ scanned) :
    view seed layer tree leaf word initial step (scanned+1) i = view seed layer tree leaf word initial step scanned i := by
  simp only [view,show i.val < scanned+1 ↔ i.val < scanned from by omega]

theorem view_active (seed : WotsChain.Node) (layer tree leaf : Nat) (word : List Nat) (initial : Fin 36 → Sphincs.Bytes)
    (step : Nat) (i : Fin 36) (h : word.getD i.val 0 ≤ step) :
    view seed layer tree leaf word initial step (i.val+1) i =
      chainHash seed layer tree leaf i.val step (view seed layer tree leaf word initial step i.val i) := by
  simp only [view,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _),progress_succ,ite_eq_left h]

theorem view_inactive (seed : WotsChain.Node) (layer tree leaf : Nat) (word : List Nat) (initial : Fin 36 → Sphincs.Bytes)
    (step scanned : Nat) (i : Fin 36) (h : ¬word.getD scanned 0 ≤ step) :
    view seed layer tree leaf word initial step (scanned+1) i = view seed layer tree leaf word initial step scanned i := by
  by_cases he : i.val = scanned
  · subst scanned
    simp only [view,ite_eq_left (Nat.lt_succ_self _),ite_eq_right (Nat.lt_irrefl _),progress_succ,ite_eq_right h]
  · exact view_other seed layer tree leaf word initial step scanned i he

structure Pending (seed : WotsChain.Node) (layer tree leaf : Nat) (chains : Aeneas.Std.Array Usize width)
    (steps : Aeneas.Std.Array U8 width) (count : Nat) (values : Aeneas.Std.Array WotsChain.Node 36#usize)
    (expected : Fin 36 → Sphincs.Bytes) : Prop where
  settled (i : Fin 36) (h : ¬queued chains count i.val) : TweakableBridge.nativeNode (values[i.val]!) = expected i
  pending (l : Nat) (hl : l < count) (i : Fin 36) (hi : (chains[l]!).val = i.val) :
    chainHash seed layer tree leaf i.val (steps[l]!).val (TweakableBridge.nativeNode (values[i.val]!)) = expected i

theorem pending_append {seed layer tree leaf chains steps values expected}
    {count chain : Usize} {step : U8} (hi : chain.val < 36) (hc : count.val < width.val)
    (h : Pending seed layer tree leaf chains steps count.val values expected) (fresh : ¬queued chains count.val chain.val)
    (next : Fin 36 → Sphincs.Bytes)
    (same : ∀ i : Fin 36, i.val ≠ chain.val → next i = expected i)
    (changed : next ⟨chain.val,hi⟩ = chainHash seed layer tree leaf chain.val step.val (expected ⟨chain.val,hi⟩)) :
    Pending seed layer tree leaf (chains.set count chain) (steps.set count step) (count.val+1) values next := by
  constructor
  · intro i hfree
    rw [queued_append chains count chain hc] at hfree
    rw [same i (by tauto)]
    exact h.settled i (by tauto)
  · intro l hl i hidx
    have hw : l < width.val := by omega
    rw [BatchNodes.array_set_read chains count chain l hw] at hidx
    rw [BatchNodes.array_set_read steps count step l hw]
    by_cases he : l = count.val
    · simp only [ite_eq_left he] at hidx ⊢
      have eq : i = ⟨chain.val,hi⟩ := Fin.ext hidx.symm
      subst i
      rw [h.settled _ fresh,changed]
    · simp only [ite_eq_right he] at hidx ⊢
      have hl' : l < count.val := by omega
      have hne : i.val ≠ chain.val := by
        intro e
        exact fresh ⟨l,hl',hw,e.symm.trans hidx.symm⟩
      rw [same i hne]
      exact h.pending l hl' i hidx

theorem dropped_pending {seed layer tree leaf chains steps count values expected}
    (p : Pending seed layer tree leaf chains steps count values expected)
    (newValues : Aeneas.Std.Array WotsChain.Node 36#usize)
    (hashes : Aeneas.Std.Array WotsChain.Node width) (hsc : newValues = scatter chains hashes width.val 0 values)
    (hc : count = width.val) (hchains : ∀ j < width.val, (chains[j]!).val < 36)
    (hh : ∀ l < width.val, TweakableBridge.nativeNode (hashes[l]!) = chainHash seed layer tree leaf
      (chains[l]!).val (steps[l]!).val (TweakableBridge.nativeNode (values[(chains[l]!).val]!))) :
    Pending seed layer tree leaf chains steps 0 newValues expected := by
  subst count
  let f := fun j => if h : j < 36 then expected ⟨j,h⟩ else []
  have hm (l : Nat) (h : l < width.val) : TweakableBridge.nativeNode (hashes[l]!) = f (chains[l]!).val := by
    rw [hh l h]
    simpa only [f,dite_eq_left (hchains l h)] using p.pending l h ⟨_,hchains l h⟩ rfl
  constructor
  · intro i _
    rw [hsc,scatter_native chains hashes f hm i.val i.isLt width.val 0 values (by omega)]
    by_cases h : queued chains width.val i.val
    · rw [ite_eq_left ((queued_full chains i.val).mpr h)]
      simp only [f,dite_eq_left i.isLt]
    · rw [ite_eq_right (fun hs => h ((queued_full chains i.val).mp hs))]
      exact p.settled i h
  · intro l hl
    omega

theorem next_ready {word step scanned chains steps count carry}
    (q : QueueState word step scanned chains steps count carry) (hi : scanned < 36)
    (he : word.getD scanned 0 ≤ step) (hf : count+1 = width.val) : width.val ≤ rank word step 36 := by
  cases hc : carry with
  | true => exact q.ready hc
  | false =>
    have hn := q.beforeFirst hc
    have hl := rank_index word step (scanned+1) 36 (by omega)
    rw [rank,ite_eq_left he] at hl
    omega

theorem enqueue_state {word : List Nat} {step : Nat} {index count : Usize} {carry chains steps}
    (phase : U8) (hphase : phase.val = step) (q : QueueState word step index.val chains steps count.val carry)
    (hi : index.val < 36) (he : word.getD index.val 0 ≤ step) (hb : count.val+1 < width.val) :
    QueueState word step (index.val+1) (chains.set count index) (steps.set count phase) (count.val+1) carry := by
  refine ⟨hb,queue_distinct_append chains count index q.bound q.distinct q.fresh,q.ready,?_,?_⟩
  · intro hc
    have h := q.beforeFirst hc
    rw [rank,ite_eq_left he]
    omega
  · exact queue_appended_events phase hphase q hi he

end RustCrypto.WotsAvx2

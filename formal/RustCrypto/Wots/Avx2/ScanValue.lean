module
public import RustCrypto.Wots.Avx2.QueueFacts
public import RustCrypto.Wots.Avx2.Step
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.BatchNodes (width)

def rank (word : List Nat) (step : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => rank word step i + if word.getD i 0 ≤ step then 1 else 0

def base (word : List Nat) : Nat → Nat
  | 0 => 0
  | s+1 => base word s + rank word s 36

def position (word : List Nat) (step index : Nat) := base word step + rank word step index

theorem rank_step (word : List Nat) (s i : Nat) : rank word s i ≤ rank word (s+1) i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    simp only [rank]
    by_cases h : word.getD i 0 ≤ s
    · rw [ite_eq_left h,ite_eq_left (by omega : word.getD i 0 ≤ s+1)]
      omega
    · rw [ite_eq_right h]
      split <;> omega

theorem rank_index (word : List Nat) (step i j : Nat) (h : i ≤ j) : rank word step i ≤ rank word step j := by
  induction j with
  | zero =>
    obtain rfl : i = 0 := by omega
    exact Nat.le_refl _
  | succ j ih =>
    by_cases he : i = j+1
    · rw [he]
    · have hle := ih (by omega)
      rw [rank]
      omega

/-- Each live lane carries its event's absolute position and the source step at which it was selected. -/
structure QueueState (word : List Nat) (step scanned : Nat) (chains : Aeneas.Std.Array Usize width)
    (steps : Aeneas.Std.Array U8 width) (count : Nat) (carry : Bool) : Prop where
  bound : count < width.val
  distinct : queueDistinct chains count
  ready : carry = true → width.val ≤ rank word step 36
  beforeFirst : carry = false → count ≤ rank word step scanned
  event (l : Nat) (hl : l < count) :
    let i := (chains[l]!).val
    let s := (steps[l]!).val
    i < 36 ∧ word.getD i 0 ≤ s ∧ (s = step ∧ i < scanned ∨ s+1 = step ∧ width.val ≤ rank word s 36) ∧
      position word s i + count = position word step scanned + l

theorem QueueState.fresh {word step scanned chains steps count carry}
    (q : QueueState word step scanned chains steps count carry) : ¬queued chains count scanned := by
  rintro ⟨l,hl,_,he⟩
  obtain ⟨_,_,hs,hr⟩ := q.event l hl
  rw [←he] at hs hr
  rcases hs with ⟨_,h⟩ | ⟨hold,hwide⟩
  · omega
  · let s := (steps[l]!).val
    change s+1 = step at hold
    change width.val ≤ rank word s 36 at hwide
    subst step
    have hm := rank_step word s scanned
    have hb := q.bound
    change position word s scanned + count = position word (s+1) scanned + l at hr
    simp only [position,base] at hr
    omega

theorem QueueState.chain_bound {word step scanned chains steps count carry}
    (q : QueueState word step scanned chains steps count carry) (l : Nat) (hl : l < count) : (chains[l]!).val < 36 :=
  (q.event l hl).1

theorem empty_state (word : List Nat) (step scanned : Nat) (chains : Aeneas.Std.Array Usize width)
    (steps : Aeneas.Std.Array U8 width) (carry : Bool) (hr : carry = true → width.val ≤ rank word step 36) :
    QueueState word step scanned chains steps 0 carry :=
  ⟨by decide,queue_distinct_zero chains,hr,fun _ => Nat.zero_le _,fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

end RustCrypto.WotsAvx2

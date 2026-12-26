module
public import SharedShake.Contracts

@[expose] public section
namespace SharedShake.Optimized
open LeanCrypto LeanCrypto.Shake
open Batching.KeccakModel (project)
set_option maxHeartbeats 1000000

open EthLib.Cryptography.Hash
open Batching.KeccakModel (source)

/-- Each work index is filled by exactly the indicated input. The converse
    map, from the writing loop to the work index, is checked by lane_order. -/
theorem scatter : ∀ i : Fin 25, source[i] < 25 ∧
    Rust.destination (source[i] % 5) (source[i] / 5) = i.val := by decide

def round (s : Rust.Words) (ir : Fin 24) : Rust.Words :=
  let atWord := fun i : Nat => s ⟨i % 25, by omega⟩
  let col := fun x => atWord x ^^^ atWord (x+5) ^^^ atWord (x+10) ^^^ atWord (x+15) ^^^ atWord (x+20)
  let work := fun i : Nat =>
    let j := source[i % 25]
    let x := j % 5
    let d := col ((x+4)%5) ^^^ Keccak.rotl (col ((x+1)%5)) 1
    Keccak.rotl (atWord j ^^^ d) (Rust.rotations.getD j 0)
  fun i =>
    let x := i.val % 5
    let y := i.val / 5
    let v := work i.val ^^^ (~~~work ((x+1)%5 + 5*y) &&& work ((x+2)%5 + 5*y))
    if i.val = 0 then v ^^^ Rust.rounds.getD ir.val 0 else v

def view (s : Rust.Words) := project (fun i (_ : Fin 1) => s i) 0

theorem round_eq (s : Rust.Words) (ir : Fin 24) :
    view (round s ir) = Keccak.round ir (view s) := by
  have rc : Rust.rounds.getD ir.val 0 = Keccak.RC[ir] := by
    rw [permutation_tables.1]
    simp [getElem?_pos (c := Keccak.RC) (i := ir.val) ir.isLt]
    rfl
  unfold round
  simp only [rc]
  rfl

def scalar (s : State) : State :=
  unpack (view ((List.finRange 24).foldl round (fun i => pack (fun _ : Fin 1 => s) i 0)))

theorem permutation : scalar = keccak := by
  have fold (xs : List (Fin 24)) (s : Rust.Words) :
      view (xs.foldl round s) = xs.foldl (fun t ir => Keccak.round ir t) (view s) := by
    induction xs generalizing s with
    | nil => rfl
    | cons ir xs ih => rw [List.foldl_cons, ih, round_eq]; rfl
  funext s
  unfold scalar keccak
  rw [fold, show List.finRange 24 = Batching.KeccakModel.indices by decide,
    Batching.KeccakModel.scalar_rounds]
  rfl

def words (s : State) : Rust.Words := fun i => pack (fun _ : Fin 1 => s) i 0

theorem bytes_words (s : State) : bytes (words s) = s := by
  funext i
  unfold bytes words pack
  rw [loadLE_byte _ ⟨i.val % 8, by omega⟩]
  exact congrArg s (Fin.ext (Nat.div_add_mod i.val 8))

variable (m : Mode)

private theorem capacity : 0 < rate m ∧ rate m ≤ 200 := by cases m <;> decide

/-- Re-evaluating the split length on the unconsumed suffix of a block
    gives precisely the remaining part of the original block. -/
theorem split_remaining (p len off : Nat) (h : off ≤ min len (rate m - p)) :
    min (len - off) (rate m - (p + off)) = min len (rate m - p) - off := by omega

def advance (s : State) (p : Nat) : Absorber :=
  if p = rate m then ⟨scalar s, 0⟩ else ⟨s, p⟩

def putByte (a : Absorber) (b : UInt8) : Absorber :=
  advance m (bytes (Rust.xorLane (words a.state) (a.pos / 8)
    (b.toUInt64 <<< UInt64.ofNat (8 * (a.pos % 8))))) (a.pos + Rust.steps.1)

theorem putByte_eq (a : Absorber) (b : UInt8) : putByte m a b = push m keccak a b := by
  rw [putByte, xor_byte, bytes_words, (parameters m).2.2]
  simp only [advance, permutation, push]

private def overwrite (s : State) (p : Nat) (xs : Bytes) : State :=
  fun i => if h : p ≤ i.val ∧ i.val < p + xs.length then
    s i ^^^ xs[i.val-p]'(by omega) else s i

private theorem within (a : Absorber) (xs : Bytes) (hp : a.pos < rate m)
    (h : a.pos + xs.length ≤ rate m) :
    update m keccak a xs = advance m (overwrite a.state a.pos xs) (a.pos + xs.length) := by
  induction xs generalizing a with
  | nil =>
    have same : overwrite a.state a.pos [] = a.state := by funext i; simp [overwrite]; omega
    simp [same, update, advance, Nat.ne_of_lt hp]
  | cons x xs ih =>
    rw [List.length_cons] at h
    have eq : overwrite a.state a.pos (x::xs) = overwrite (xorAt a.state a.pos x) (a.pos+1) xs := by
      funext i
      simp only [overwrite, List.length_cons, xorAt]
      by_cases hit : i.val = a.pos
      · simp [hit]; omega
      · split
        · rw [dite_eq_left (by omega)]
          simp only [show i.val - a.pos = (i.val - (a.pos+1)) + 1 by omega, List.getElem_cons_succ]
        · rw [dite_eq_right (by omega)]
    rw [eq, List.length_cons]
    change update m keccak (push m keccak a x) xs = _
    by_cases last : a.pos + 1 = rate m
    · have nil : xs = [] := List.eq_nil_of_length_eq_zero (by omega)
      have same : ∀ s, overwrite s (a.pos+1) [] = s := by intro s; funext i; simp [overwrite]; omega
      rw [nil, same]; simp [update, push, last, advance, permutation]
    · rw [ih _ (by simp [push, last]; omega) (by simp [push, last]; omega)]
      simp [push, last, Nat.add_assoc, Nat.add_comm 1]

def putWord (a : Absorber) (b : Fin 8 → UInt8) : Absorber :=
  advance m (bytes (Rust.xorLane (words a.state) (a.pos / 8) (loadLE b)))
    (a.pos + Rust.steps.2.1)

theorem putWord_eq (a : Absorber) (b : Fin 8 → UInt8)
    (aligned : a.pos % 8 = 0) (fits : a.pos + 8 ≤ rate m) :
    putWord m a b = update m keccak a (List.ofFn b) := by
  have bound := (capacity m).2
  let lane : Fin 25 := ⟨a.pos / 8, by omega⟩
  have eq : bytes (Rust.xorLane (words a.state) (a.pos / 8) (loadLE b)) =
      fun i => if i.val / 8 = a.pos / 8 then a.state i ^^^ b ⟨i.val % 8, by omega⟩
               else a.state i := by
    funext i
    rw [xor_word _ lane, bytes_words]
  rw [putWord, eq, (parameters m).2.2]
  rw [within m _ _ (by omega) (by simpa using fits)]
  simp only [List.length_ofFn]
  congr 1
  funext i
  unfold overwrite
  split
  · rw [dite_eq_left (by simp; omega), List.getElem_ofFn]
    congr 2
    apply Fin.ext
    dsimp
    omega
  · rw [dite_eq_right (by simp; omega)]

def wide (pos n : Nat) : Prop := pos % 8 = 0 ∧ 8 ≤ min n (rate m - pos)
instance (p n : Nat) : Decidable (wide m p n) := by unfold wide; infer_instance

def absorbFast (a : Absorber) (xs : Bytes) : Absorber :=
  match xs with
  | [] => a
  | x :: tail =>
    if h : wide m a.pos (tail.length + 1) then
      let b := fun i : Fin 8 => (x :: tail)[i.val]'(by unfold wide at h; simp; omega)
      absorbFast (putWord m a b) (tail.drop 7)
    else absorbFast (putByte m a x) tail
termination_by xs.length
decreasing_by all_goals simp <;> omega

theorem absorbFast_eq (a : Absorber) (xs : Bytes) (valid : a.pos < rate m) :
    absorbFast m a xs = update m keccak a xs := by
  induction xs using (measure fun l : Bytes => l.length).wf.induction generalizing a with
  | h xs ih =>
    have recStep (l : Bytes) (h : l.length < xs.length) := ih l h
    rw [absorbFast.eq_def]
    cases xs with
    | nil => rfl
    | cons x tail =>
      dsimp only
      have safe (bs : Bytes) : (update m keccak a bs).pos < rate m := by
        rw [cursor _ _ _ valid]
        exact Nat.mod_lt _ (capacity m).1
      split
      · next h =>
        unfold wide at h
        let b := fun i : Fin 8 => (x :: tail)[i.val]'(by simp; omega)
        have head : List.ofFn b = (x::tail).take 8 := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            simp only [List.getElem_ofFn, List.getElem_take, b]
        rw [putWord_eq m a b h.1 (by omega), head, recStep _ (by simp; omega) _ (safe _)]
        change update m keccak _ ((x::tail).drop 8) = _
        rw [update, update, ← List.foldl_append, List.take_append_drop]
        rfl
      · rw [putByte_eq, recStep tail (by simp) (push m keccak a x) (safe [x])]
        rfl

private theorem ready_lt (r : Absorber) (h : r.pos ≤ rate m) :
    (ready m keccak r).pos < rate m := by
  have := (capacity m).1
  unfold ready
  rw [(parameters m).2.1]
  split <;> simp <;> omega

private theorem read_chunk (s : State) (p len rest : Nat) (fits : p + len ≤ rate m) :
    read m keccak ⟨s,p⟩ (len+rest) =
      let tail := read m keccak ⟨s,p+len⟩ rest
      ((List.ofFn fun i : Fin len => s ⟨(p+i.val)%200, by omega⟩) ++ tail.1, tail.2) := by
  induction len generalizing p with
  | zero => simp
  | succ n ih =>
    have hr : ready m keccak ⟨s,p⟩ = ⟨s,p⟩ := by
      simp [ready, (parameters m).2.1, show p ≠ rate m by omega]
    rw [Nat.succ_add, read]
    simp only [hr, (parameters m).2.2]
    rw [ih _ (by omega), List.ofFn_succ]
    simp [Nat.add_assoc, Nat.add_comm 1]

def laneByte (a : Absorber) (i : Nat) : UInt8 :=
  (words a.state ⟨a.pos / 8 % 25, by omega⟩ >>> UInt64.ofNat (8*i)).toUInt8

theorem laneByte_eq (a : Absorber) (i : Nat) (small : i < 8) :
    laneByte a i = a.state ⟨(a.pos / 8 * 8 + i) % 200, by omega⟩ := by
  unfold laneByte words pack
  rw [loadLE_byte (fun j => a.state ⟨8 * (a.pos / 8 % 25) + j.val, by omega⟩) ⟨i,small⟩]
  apply congrArg a.state
  apply Fin.ext
  dsimp
  omega

def readFast (r : Absorber) : Nat → Bytes × Absorber
  | 0 => ([],r)
  | n+1 =>
    let a := ready m scalar r
    if wide m a.pos (n+1) then
      let tail := readFast ⟨a.state,a.pos + Rust.steps.2.2.2⟩ (n-7)
      ((List.ofFn fun i : Fin 8 => laneByte a i.val) ++ tail.1, tail.2)
    else
      let tail := readFast ⟨a.state,a.pos + Rust.steps.2.2.1⟩ n
      (laneByte a (a.pos%8) :: tail.1, tail.2)
termination_by n => n
decreasing_by all_goals omega

theorem readFast_eq (r : Absorber) (n : Nat) (h : r.pos ≤ rate m) :
    readFast m r n = read m keccak r n := by
  induction n using Nat.strongRecOn generalizing r with
  | ind n ih =>
    cases n with
    | zero => rw [readFast, read]
    | succ n =>
      let a := ready m keccak r
      have ha : a.pos < rate m := ready_lt m r h
      have same : read m keccak r (n+1) = read m keccak a (n+1) := by
        have hr : ready m keccak a = a := by simp [ready, (parameters m).2.1, Nat.ne_of_lt ha]
        simp only [read, hr]
        rfl
      rw [readFast, permutation, same]
      dsimp only
      split
      · next hw =>
        change wide m a.pos (n+1) at hw
        unfold wide at hw
        have eq : (fun i : Fin 8 => laneByte a i.val) =
            fun i : Fin 8 => a.state ⟨(a.pos+i.val)%200, by omega⟩ := by
          funext i
          simp only [laneByte_eq a _ i.isLt, show a.pos/8*8 = a.pos by omega]
        have step := read_chunk m a.state a.pos 8 (n-7) (by omega)
        rw [show 8+(n-7) = n+1 by omega] at step
        rw [(parameters m).2.2, ih (n-7) (by omega) ⟨a.state, a.pos+8⟩ (by dsimp; omega), eq]
        exact step.symm
      · rw [← same, read]
        have byte := laneByte_eq a (a.pos%8) (by omega)
        simp only [show a.pos/8*8 + a.pos%8 = a.pos by omega] at byte
        rw [byte, (parameters m).2.2, ih n (by omega) ⟨a.state, a.pos+1⟩ (by dsimp; omega)]

theorem access_bounds (p n : Nat) (hp : p < rate m) (hn : 0 < n) :
    let step := if wide m p n then 8 else 1
    p / 8 < 25 ∧ step ≤ n ∧ p + step ≤ rate m ∧ 0 < step := by
  have := (capacity m).2
  unfold wide
  split <;> omega

theorem read_empty (r : Absorber) : readFast m r 0 = ([],r) := by rw [readFast]

private theorem bounded (s : State) (k : Nat) (r : Absorber) (h : AtOffset m keccak s k r) :
    r.pos ≤ rate m := by
  obtain ⟨_, _, hp, _⟩ := h
  unfold ready at hp
  rw [(parameters m).2.1] at hp
  split at hp
  · omega
  · exact Nat.le_of_lt hp

def startFast (seed more : Bytes) : Absorber :=
  let saved := absorbFast m Rust.empty seed
  let a := absorbFast m (Rust.clone saved) more
  let r := Rust.finalize m (words a.state) a.pos
  ⟨bytes r.1, r.2⟩

/-- A clone may continue with any suffix. Finalization keeps the
    permutation pending even on an exact block boundary. -/
theorem start_eq (seed more : Bytes) :
    startFast m seed more = pending m (update m keccak initial (seed ++ more)) := by
  have valid : initial.pos < rate m := (capacity m).1
  have pos (bs : Bytes) : (update m keccak initial bs).pos < rate m := by
    rw [cursor m keccak initial valid]
    exact Nat.mod_lt _ (capacity m).1
  unfold startFast
  simp only [Rust.clone, show Rust.empty = initial by rfl, absorbFast_eq _ _ _ valid,
    absorbFast_eq _ _ _ (pos seed)]
  have both : update m keccak (update m keccak initial seed) more =
      update m keccak initial (seed ++ more) := by simp [update]
  rw [both, (finalize_eq m _ _ (pos _)).2.2, bytes_words]

/-- Exact output slices for every pair of read sizes, including zero,
    and the offset from which either copy can continue. -/
def StreamLaw : Prop :=
  ∀ (seed more : Bytes) (a b : Nat),
    let input := seed ++ more
    let first := readFast m (startFast m seed more) a
    let next := readFast m (Rust.clone first.2) b
    first.1 = output m keccak input a ∧
    next.1 = (Xof.read (output m keccak) ⟨input,a⟩ b).1 ∧ next.1.length = b ∧
    AtOffset m keccak (finish m keccak (update m keccak initial input)) (a+b) next.2

theorem stream_law : StreamLaw m := by
  intro seed more a b
  dsimp only [Rust.clone]
  rw [start_eq]
  have h := ready_pending m keccak (update m keccak initial (seed ++ more))
  obtain ⟨first, mid⟩ := read_eq m keccak _ _ _ h a
  rw [Nat.zero_add] at mid
  obtain ⟨second, last⟩ := read_eq m keccak _ _ _ mid b
  rw [readFast_eq _ _ _ (bounded _ _ _ _ h), readFast_eq _ _ _ (bounded _ _ _ _ mid), read_bytes]
  exact ⟨by simpa [output] using first, second, by simp [second], last⟩

theorem both_rates : StreamLaw .shake128 ∧ StreamLaw .shake256 :=
  ⟨stream_law _, stream_law _⟩

end SharedShake.Optimized

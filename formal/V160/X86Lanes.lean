module
public import Std

@[expose] public section
namespace V160.X86

/-- Controls extracted from the selected x86 bodies. A reversed output
    would put otherwise valid results into the wrong serialized openings. -/
structure Plan where
  width : Nat
  packed : Bool
  reverse : Bool
  rightOnOdd : Bool
  asm : Bool

def Plan.valid (p : Plan) :=
  ((p.width = 2 ∧ p.packed = false) ∨ (p.width = 4 ∧ p.packed = true)) ∧
  p.reverse = false ∧ p.rightOnOdd = true

variable {α β : Type}

/-- A scalar tail is reached only after every complete group. -/
def grouped (p : Plan) (f : α → β) : Nat → List α → List β
  | 0, xs => xs.map f
  | n+1, xs =>
    let lanes := (xs.take p.width).map f
    (if p.reverse then lanes.reverse else lanes) ++ grouped p f n (xs.drop p.width)

def batches (p : Plan) (f : α → β) (xs : List α) :=
  grouped p f (xs.length / p.width) xs

theorem group_order (p : Plan) (hp : p.valid) (f : α → β) (xs : List α) (n : Nat) :
    grouped p f n xs = xs.map f := by
  induction n generalizing xs with
  | zero => rfl
  | succ n ih =>
    rw [grouped, ih, hp.2.1]
    simp only [Bool.false_eq_true, ↓reduceIte, ← List.map_append, List.take_append_drop]

theorem batch_order (p : Plan) (hp : p.valid) (f : α → β) (xs : List α) :
    batches p f xs = xs.map f := group_order _ hp _ _ _

theorem batch_bounds (p : Plan) (hp : p.valid) :
    17 % p.width = 1 ∧ 40 % p.width = 0 ∧
    17 / p.width * p.width = 16 ∧ 40 / p.width * p.width = 40 := by
  rcases hp.1 with ⟨h,_⟩|⟨h,_⟩ <;> rw [h] <;> decide

/-- Induction over the synchronous lane steps, with a separate scalar
    state in each lane. This also applies to the stack and secret reader
    of each tree in sign_batch. -/
def rounds (step : Nat → α → α) (xs : List α) : List Nat → List α
  | [] => xs
  | j::tail => rounds step (xs.map (step j)) tail

theorem lane_steps (step : Nat → α → α) (xs : List α) (js : List Nat) :
    rounds step xs js = xs.map (fun x => js.foldl (fun a j => step j a) x) := by
  induction js generalizing xs with
  | nil => simp [rounds]
  | cons j js ih => rw [rounds, ih, List.map_map]; rfl

/-- Every tree in a FORS batch takes the same merge branch, even though
    its global position and selected opening differ from the first lane. -/
theorem merge_bit (tree leaf z : Nat) (hz : z < 10) :
    (tree * 2^10 + leaf) / 2^z % 2 = leaf / 2^z % 2 := by
  have eq : tree * 2^10 = 2^z * (2^(10-z) * tree) := by
    rw [← Nat.mul_assoc, ← Nat.pow_add, Nat.add_sub_of_le (by omega), Nat.mul_comm]
  have even : 2 ∣ 2^(10-z) * tree :=
    Nat.dvd_mul_right_of_dvd (show 2^1 ∣ 2^(10-z) from Nat.pow_dvd_pow 2 (by omega)) _
  rw [eq, Nat.add_comm, Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.add_mod,
    Nat.mod_eq_zero_of_dvd even, Nat.add_zero, Nat.mod_mod]

def parent (p : Plan) (compress : α → α → β) (value sibling : α) (index : Nat) :=
  if decide (index % 2 ≠ 0) == p.rightOnOdd then compress sibling value else compress value sibling

theorem parent_order (p : Plan) (hp : p.valid) (compress : α → α → β)
    (value sibling : α) (index : Nat) :
    parent p compress value sibling index =
      if index % 2 = 0 then compress value sibling else compress sibling value := by
  simp [parent, hp.2.2]
  split <;> split <;> first | rfl | omega

/-- AVX2 writes just the low byte of a four-byte big-endian step into
    the packed input. SSE2 writes the whole position again. -/
def stepIndex (p : Plan) (step : Nat) := if p.packed then step.toUInt8.toNat else step

theorem step_index (p : Plan) (step : Nat) (hs : step < 15) : stepIndex p step = step := by
  simp [stepIndex, Nat.toUInt8, UInt8.toNat_ofNat', Nat.mod_eq_of_lt (by omega : step < 256)]

/-- The active lanes form an increasing subsequence of the next step.
    Once a group is full, the old suffix begins at or after the number
    of lanes needed to finish the next group. -/
theorem crossing {old next : List Nat} (growth : old.Sublist next) (unique : next.Nodup)
    (done needed : Nat) (h : needed ≤ done) :
    (old.drop done ++ next.take needed).Nodup := by
  have disjoint := List.nodup_append.mp
    (show (next.take needed ++ next.drop needed).Nodup by rwa [List.take_append_drop])
  have sub : (old.drop done).Sublist (next.drop needed) := by
    rw [show done = needed + (done-needed) by omega, ← List.drop_drop]
    exact (List.drop_sublist _ _).trans (growth.drop needed)
  exact List.nodup_append.mpr ⟨disjoint.2.1.sublist sub, disjoint.1,
    fun a ha b hb eq => disjoint.2.2 b hb a (sub.subset ha) eq.symm⟩

def active (count : Nat) (digit : Nat → Nat) (step : Nat) := (List.range count).filter fun i => digit i ≤ step

theorem active_grows (count : Nat) (digit : Nat → Nat) (step : Nat) :
    (active count digit step).Sublist (active count digit (step+1)) ∧ (active count digit step).Nodup := by
  refine ⟨?_, List.nodup_range.sublist List.filter_sublist⟩
  have eq : (active count digit (step+1)).filter (fun i => digit i ≤ step) = active count digit step := by
    unfold active
    rw [List.filter_filter]
    congr 1
    funext i
    by_cases h : digit i ≤ step
    · simp [h, show digit i ≤ step+1 by omega]
    · simp [h]
  rw [← eq]
  exact List.filter_sublist

abbrev Job := Nat × Nat

def scatter (op : Nat → Nat → α → α) (snapshot current : Nat → α) (j : Job) :=
  fun i => if i = j.1 then op i j.2 (snapshot i) else current i

def serial (op : Nat → Nat → α → α) (current : Nat → α) (j : Job) :=
  scatter op current current j

/-- Gather all inputs before writing any lane. Distinct indices are
    essential for equivalence to scalar updates, even across steps. -/
theorem recover_group (op : Nat → Nat → α → α) (snapshot current : Nat → α)
    (jobs : List Job) (unique : (jobs.map Prod.fst).Nodup)
    (same : ∀ i ∈ jobs.map Prod.fst, snapshot i = current i) :
    jobs.foldl (scatter op snapshot) current = jobs.foldl (serial op) current := by
  induction jobs generalizing current with
  | nil => rfl
  | cons j js ih =>
    simp only [List.map_cons,List.nodup_cons] at unique
    have eq : scatter op snapshot current j = serial op current j := by
      funext i
      unfold serial scatter
      by_cases h : i = j.1
      · simp [h, same j.1 (by simp)]
      · simp [h]
    rw [List.foldl_cons, List.foldl_cons, eq]
    apply ih _ unique.2
    intro i hi
    have ne : i ≠ j.1 := by rintro rfl; exact unique.1 hi
    simp [serial, scatter, ne, same i (List.mem_cons_of_mem _ hi)]


theorem ranges (digit n : Nat) :
    ((List.range n).filter (fun t => digit ≤ t)) = List.range' digit (n-digit) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range_succ, List.filter_append, ih]
    by_cases h : digit ≤ n
    · rw [show n+1-digit = (n-digit)+1 by omega, List.range'_concat]
      simp [h,Nat.add_sub_of_le h]
    · simp [h, show n+1-digit = n-digit by omega]

/-- The pending suffix is retained only after the first completed group.
    The terminal case drains any tail using scalar hashes. -/
def dispatch (p : Plan) (pending : List Job) (canCarry : Bool) : List (List Job) → List Job
  | [] => pending
  | row::rows =>
    let work := pending ++ row
    let full := work.length / p.width * p.width
    let done := batches p id (work.take full)
    let tail := work.drop full
    if canCarry || full != 0 then done ++ dispatch p tail true rows
    else done ++ tail ++ dispatch p [] false rows

theorem dispatch_order (p : Plan) (hp : p.valid) (pending : List Job) (carry : Bool)
    (rows : List (List Job)) : dispatch p pending carry rows = pending ++ rows.flatten := by
  induction rows generalizing pending carry with
  | nil => simp [dispatch]
  | cons row rows ih =>
    rw [dispatch]
    simp only [batch_order p hp, List.map_id]
    split <;> rw [ih] <;> simp [← List.append_assoc]

def jobs (count : Nat) (digit : Nat → Nat) (step : Nat) :=
  (active count digit step).map fun i => (i,step)

def trace (p : Plan) (count : Nat) (digit : Nat → Nat) (i : Nat) :=
  let queue := dispatch p [] false ((List.range 15).map (jobs count digit))
  (queue.filter (fun job => job.1 == i)).map Prod.snd

theorem trace_eq (p : Plan) (hp : p.valid) (count : Nat) (digit : Nat → Nat) (i : Nat)
    (hi : i < count) :
    trace p count digit i = (List.range 15).filter fun step => digit i ≤ step := by
  have row (t : Nat) :
      ((jobs count digit t).filter (fun job => job.1 == i)).map Prod.snd =
        (if digit i ≤ t then [t] else []) := by
    unfold jobs active
    rw [List.filter_map, List.filter_filter, List.map_map]
    have pred : (fun x => (x == i) && decide (digit x ≤ t)) =
        (fun x => (x == i) && decide (digit i ≤ t)) := by
      funext x
      by_cases e : x = i
      · rw [e]
      · rw [beq_eq_false_iff_ne.mpr e]; rfl
    dsimp only [Function.comp_def]
    rw [pred]
    have one : (List.range count).filter (· == i) = [i] := by
      have aux (xs : List Nat) (hd : xs.Nodup) (hm : i ∈ xs) :
          xs.filter (· == i) = [i] := by
        induction xs with
        | nil => simp at hm
        | cons a xs ih =>
          obtain ⟨h,hh⟩ := List.nodup_cons.mp hd
          by_cases e : a = i
          · subst a
            have none : xs.filter (· == i) = [] := by
              apply List.filter_eq_nil_iff.mpr
              intro x hx
              exact fun eq => h ((beq_iff_eq.mp eq) ▸ hx)
            simp [none]
          · have mem : i ∈ xs := (List.mem_cons.mp hm).resolve_left (Ne.symm e)
            simp [e, ih hh mem]
      exact aux _ List.nodup_range (List.mem_range.mpr hi)
    by_cases h : digit i ≤ t <;> simp [h, one]
  rw [trace, dispatch_order p hp, List.nil_append]
  generalize List.range 15 = steps
  induction steps with
  | nil => rfl
  | cons j js ih =>
    rw [List.map_cons, List.flatten_cons, List.filter_append, List.map_append, row, ih]
    by_cases h : digit i ≤ j <;> simp [h]

end V160.X86

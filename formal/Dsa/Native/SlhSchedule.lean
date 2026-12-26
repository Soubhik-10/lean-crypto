module
public import Dsa.Native.Slh

@[expose] public section
namespace Dsa.Native.Slh.Schedule

/-- A pending WOTS+ chain keeps its absolute destination across refills. -/
structure Job (α : Type) where
  chain : Nat
  step : Nat
  value : α

variable {α : Type} (w : Wots α) (width : Nat)

def advance (j : Job α) : Job α :=
  ⟨j.chain, j.step + 1, w.step j.chain j.step j.value⟩

def result (j : Job α) := (j.chain, w.walk j.chain j.step 15 j.value)

theorem advance_eq (j : Job α) (active : j.step < 15) :
    result w (advance w j) = result w j := by
  simp only [result, advance, Wots.walk]
  rw [show 15-j.step = 15-(j.step+1)+1 by omega, List.range'_succ]
  rfl

/-- One iteration hashes the full set at the named chain and step.
    Retired chains are written to their original slots. Only unfinished
    indices are compacted. Fifteen is a bound on consecutive full issues. -/
def drain : Nat → List (Job α) → List (Nat × α) × List (Job α)
  | 0, active => ([],active)
  | fuel+1, active =>
    if active.length = width then
      let next := active.map (advance w)
      let done := next.filter (fun j => !(j.step < 15))
      let more := drain fuel (next.filter (fun j => j.step < 15))
      (done.map (fun j => (j.chain,j.value)) ++ more.1, more.2)
    else ([],active)

def Live (q : List (Job α)) (fuel : Nat) : Prop :=
  ∀ j ∈ q, j.step < 15 ∧ 15 ≤ j.step + fuel

theorem drain_eq (pos : 0 < width) (fuel : Nat) (q : List (Job α))
    (bound : q.length ≤ width) (live : Live q fuel) :
    let run := drain w width fuel q
    run.2.length < width ∧ Live run.2 15 ∧
      (run.1 ++ run.2.map (result w)).Perm (q.map (result w)) := by
  dsimp only
  induction fuel generalizing q with
  | zero =>
    have empty : q = [] := by
      cases q with
      | nil => rfl
      | cons j js => have := live j (by simp); omega
    simp [empty, drain, Live, pos]
  | succ fuel ih =>
    rw [drain]
    split
    · let next := q.map (advance w)
      let active := next.filter fun j => j.step < 15
      let done := next.filter fun j => !(j.step < 15)
      have len : active.length ≤ width :=
        Nat.le_trans (List.length_filter_le ..) (by simpa [next])
      have remaining : Live active fuel := by
        intro j hj
        obtain ⟨mem,lt⟩ := List.mem_filter.mp hj
        obtain ⟨i,hi,rfl⟩ := List.mem_map.mp mem
        have h := live i hi
        refine ⟨of_decide_eq_true lt, ?_⟩
        change 15 ≤ i.step + 1 + fuel
        omega
      obtain ⟨space,within,perm⟩ := ih active len remaining
      have completed : done.map (fun j => (j.chain,j.value)) = done.map (result w) := by
        apply List.map_congr_left
        intro j hj
        have h : 15 ≤ j.step := by simpa using (List.mem_filter.mp hj).2
        simp [result, Wots.walk, Nat.sub_eq_zero_of_le h]
      have partition : (done ++ active).Perm next := by
        simpa [done,active] using List.filter_append_perm (fun j : Job α => !(j.step < 15)) next
      have move : next.map (result w) = q.map (result w) := by
        rw [show next = q.map (advance w) from rfl, List.map_map]
        exact List.map_congr_left fun j hj => advance_eq w j (live j hj).1
      refine ⟨space,within,?_⟩
      have step := partition.map (result w)
      rw [List.map_append,move] at step
      rw [List.append_assoc, completed]
      exact (perm.append_left _).trans step
    · refine ⟨by dsimp only; omega, ?_, List.Perm.refl _⟩
      exact fun j hj => ⟨(live j hj).1, by omega⟩

def refill (q : List (Job α)) : List (Job α) → List (Nat × α)
  | [] => q.map (result w)
  | j :: rest =>
    if j.step = 15 then (j.chain,j.value) :: refill q rest
    else
      let run := drain w width 15 (q ++ [j])
      run.1 ++ refill run.2 rest

theorem refill_eq (pos : 0 < width) (q jobs : List (Job α)) (space : q.length < width)
    (live : Live q 15) (valid : ∀ j ∈ jobs, j.step ≤ 15) :
    (refill w width q jobs).Perm ((q ++ jobs).map (result w)) := by
  induction jobs generalizing q with
  | nil => simp [refill]
  | cons j rest ih =>
    have ok := valid j (by simp)
    have tail := fun i hi => valid i (List.mem_cons_of_mem j hi)
    rw [refill]
    split
    · next finished =>
      have done : (j.chain,j.value) = result w j := by simp [result, Wots.walk, finished]
      rw [done]
      exact ((ih q space live tail).cons _).trans (by simp; exact List.perm_middle.symm)
    · obtain ⟨bound,valid',perm⟩ := drain_eq w width pos 15 (q ++ [j]) (by simp; omega) (by
        intro i hi
        rcases List.mem_append.mp hi with m | m
        · exact live i m
        · simp at m; subst i; omega)
      have next := ih (drain w width 15 (q ++ [j])).2 bound valid' tail
      rw [List.map_append (l₂ := rest)] at next
      have out := next.append_left (drain w width 15 (q ++ [j])).1
      rw [← List.append_assoc] at out
      exact out.trans ((perm.append_right _).trans (by simp))

private theorem lookup (pairs : List (Nat × α)) (i : Nat) (x : α)
    (keys : (pairs.map Prod.fst).Nodup) (hit : (i,x) ∈ pairs) : pairs.lookup i = some x := by
  induction pairs with
  | nil => contradiction
  | cons pair rest ih =>
    rcases pair with ⟨k,v⟩
    simp only [List.map_cons,List.nodup_cons] at keys
    rcases List.mem_cons.mp hit with eq | mem
    · cases eq
      simp
    · have ne : i ≠ k := by
        rintro rfl
        exact keys.1 (List.mem_map.mpr ⟨_,mem,rfl⟩)
      simp [List.lookup_cons, beq_eq_false_iff_ne.mpr ne, ih keys.2 mem]

/-- Scatter by the original chain index before absorbing the 16 slots.
    The fallback value is unobservable because each slot was written. -/
def window (jobs : List (Job α)) :=
  let writes := refill w width [] jobs
  jobs.map fun j => (writes.lookup j.chain).getD j.value

theorem window_eq (pos : 0 < width) (jobs : List (Job α))
    (valid : ∀ j ∈ jobs, j.step ≤ 15) (unique : (jobs.map Job.chain).Nodup) :
    window w width jobs = jobs.map (fun j => (result w j).2) := by
  have perm := refill_eq w width pos [] jobs pos (by simp [Live]) valid
  have once := (perm.map Prod.fst).symm.nodup (by simpa [List.map_map, Function.comp_def, result])
  apply List.map_congr_left
  intro j hj
  have hit := perm.mem_iff.mpr (List.mem_map.mpr ⟨j,hj,rfl⟩)
  rw [lookup _ _ _ once hit]
  rfl

def windows : Nat → List (Job α) → List α
  | 0, jobs => jobs.map (fun j => (result w j).2)
  | k+1, jobs => window w width (jobs.take 16) ++ windows k (jobs.drop 16)

private theorem windows_eq (pos : 0 < width) (k : Nat) (jobs : List (Job α))
    (valid : ∀ j ∈ jobs, j.step ≤ 15) (unique : (jobs.map Job.chain).Nodup) :
    windows w width k jobs = jobs.map (fun j => (result w j).2) := by
  induction k generalizing jobs with
  | zero => rfl
  | succ k ih =>
    rw [windows, window_eq _ _ pos _ (fun j hj => valid j (List.mem_of_mem_take hj))
      ((List.take_sublist ..).map _ |>.nodup unique),
      ih _ (fun j hj => valid j (List.mem_of_mem_drop hj))
        ((List.drop_sublist ..).map _ |>.nodup unique),
      ← List.map_append, List.take_append_drop]

def jobs (ds : List Nat) (sig : List α) :=
  ((ds.zip sig).zipIdx).map fun ((d,x),i) => (⟨i,d,x⟩ : Job α)

def recover (msg : LeanCrypto.Bytes) (sig : List α) :=
  let tasks := jobs (digits msg) sig
  w.finish (windows w width (tasks.length / 16) tasks)

theorem recover_eq (pos : 0 < width) (msg : LeanCrypto.Bytes) (small : msg.length ≤ 32)
    (sig : List α) : recover w width msg sig = w.recover msg sig := by
  have valid : ∀ j ∈ jobs (digits msg) sig, j.step ≤ 15 := by
    intro j hj
    obtain ⟨⟨⟨d,x⟩,i⟩,mem,rfl⟩ := List.mem_map.mp hj
    exact (digits_spec msg small).2.2.1 d
      (List.of_mem_zip (List.fst_mem_of_mem_zipIdx mem)).1
  have unique : ((jobs (digits msg) sig).map Job.chain).Nodup := by
    unfold jobs
    rw [List.map_map]
    change (List.map Prod.snd _).Nodup
    rw [List.zipIdx_map_snd]
    exact List.nodup_range'
  have order (ds : List Nat) (xs : List α) (start : Nat) :
      ((ds.zip xs).zipIdx start).map (fun ((d,x),i) => w.walk i d 15 x) =
        List.zipWith (fun p x => w.walk p.2 p.1 15 x) (ds.zipIdx start) xs := by
    induction ds generalizing start xs with
    | nil => rfl
    | cons d rest ih =>
      cases xs with
      | nil => rfl
      | cons x xs => simp [ih]
  unfold recover
  dsimp only
  rw [windows_eq _ _ pos _ _ valid unique]
  unfold jobs
  rw [List.map_map]
  exact congrArg w.finish (order _ _ 0)

/-- Consecutive groups followed by the scalar suffix. -/
def positions (count : Nat) :=
  (List.range (count / width)).flatMap (fun g => List.range' (g * width) width) ++
    List.range' (count / width * width) (count % width)

theorem positions_eq (count : Nat) :
    positions width count = List.range' 0 count := by
  have full (k : Nat) : (List.range k).flatMap (fun g => List.range' (g * width) width) =
      List.range' 0 (k * width) := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul]
      simpa using List.range'_append_1 (s := 0) (m := k*width) (n := width)
  rw [positions, full]
  simpa [Nat.div_add_mod, Nat.mul_comm _ width] using
    List.range'_append_1 (s := 0) (m := count / width * width) (n := count % width)

/-- Chain value and selected signature slot after the public step test.
    The final iteration saves digit 15 without performing a sixteenth hash. -/
def signing (i digit : Nat) : Nat → α × Option α
  | 0 => (w.secret i, if digit = 0 then some (w.secret i) else none)
  | j+1 =>
    let before := signing i digit j
    let value := w.step i j before.1
    (value, if digit = j+1 then some value else before.2)

theorem signing_eq (i digit j : Nat) :
    signing w i digit j = (w.walk i 0 j (w.secret i),
      if digit ≤ j then some (w.walk i 0 digit (w.secret i)) else none) := by
  induction j with
  | zero => by_cases h : digit = 0 <;> simp [signing, Wots.walk, h]
  | succ j ih =>
    have step : w.walk i 0 (j+1) (w.secret i) = w.step i j (w.walk i 0 j (w.secret i)) := by
      simp only [Wots.walk, Nat.sub_zero, ← List.range'_append_1 (m := j) (n := 1)]
      simp
    rw [signing, ih, step]
    by_cases eq : digit = j+1
    · simp [eq, step]
    · simp [eq, show digit ≤ j+1 ↔ digit ≤ j by omega]

theorem leaf_eq (msg : LeanCrypto.Bytes) (small : msg.length ≤ 32) :
    w.finish ((positions width (2*msg.length+3)).map fun i =>
      (signing w i ((digits msg).getD i 0) 15).1) = w.leaf msg.length ∧
    ((digits msg).zipIdx.map fun p => (signing w p.2 p.1 15).2) =
      (w.sign msg).map some := by
  constructor
  · simp [positions_eq width, signing_eq, Wots.leaf]
  · rw [Wots.sign, List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [signing_eq, (digits_spec msg small).2.2.1 _ (List.fst_mem_of_mem_zipIdx hp)]

variable (f : Fors α)

/-- Both group paths retain the global FORS address. The selected secret
    is copied before computing the public leaf. -/
def group (first count target : Nat) :=
  let slots := List.range' first count
  let secrets := slots.map f.secret
  (if count = width then List.zipWith f.hash slots secrets
   else slots.map fun i => f.hash i (f.secret i),
   if first ≤ target then secrets[target-first]? else none)

theorem group_eq (first count target : Nat) :
    group width f first count target =
      ((List.range' first count).map (fun i => f.hash i (f.secret i)),
       if first ≤ target ∧ target < first+count then some (f.secret target) else none) := by
  simp only [group, List.zipWith_map_right, List.zipWith_self, ite_self]
  by_cases ge : first ≤ target
  · by_cases lt : target < first + count
    · simp [ge, lt, List.getElem?_eq_getElem (show target - first <
        ((List.range' first count).map f.secret).length by simp; omega), Nat.add_sub_of_le ge]
    · simp [ge, lt, List.getElem?_eq_none (show ((List.range' first count).map f.secret).length ≤
        target - first by simp; omega)]
  · simp [ge]

def root (i : Nat) (part : α × List α) :=
  part.2.zipIdx.foldlM (m := Id) (fun value (sibling,level) =>
    let pair := if i >>> level &&& 1 ≠ 0 then (sibling,value) else (value,sibling)
    f.parent (level+1) (i >>> (level+1)) pair) (f.hash i part.1)

theorem roots_eq (targets : List Nat) (parts : List (α × List α)) :
    f.finish (List.zipWith (fun i part => root f i part) targets parts) = f.verify targets parts := by
  simp only [Fors.verify, root, LeanCrypto.Merkle.climb, Nat.shiftRight_eq_div_pow,
    Nat.and_one_is_mod, ne_eq, ite_not]

theorem cached_leaf (first count target j : Nat) (inRange : j < count) :
    (group width f first count target).1[j]? =
      some (f.hash (first+j) (f.secret (first+j))) := by
  rw [group_eq, List.getElem?_eq_getElem (by simp [inRange])]
  simp

/-- Complete SIMD groups are absorbed in increasing lane order.
    Any residual pair of index and path uses the scalar climb. -/
def groups : Nat → List (Nat × α × List α) → List α
  | 0, rows => rows.map fun (i,part) =>
    LeanCrypto.Merkle.climb Prod.mk f.parent (f.hash i part.1) i part.2
  | k+1, rows =>
    ((rows.take width).map fun (i,part) => root f i part) ++ groups k (rows.drop width)

theorem grouped_roots (targets : List Nat) (parts : List (α × List α)) :
    f.finish (groups width f (targets.length / width) (targets.zip parts)) = f.verify targets parts := by
  have order (k : Nat) (rows : List (Nat × α × List α)) :
      groups width f k rows = rows.map (fun p => root f p.1 p.2) := by
    induction k generalizing rows with
    | zero =>
      simp only [groups, root, LeanCrypto.Merkle.climb, Nat.shiftRight_eq_div_pow,
        Nat.and_one_is_mod, ne_eq, ite_not]
    | succ k ih =>
      rw [groups, ih, ← List.map_append, List.take_append_drop]
  rw [order, ← roots_eq]
  simp only [List.zip, List.map_zipWith]

end Dsa.Native.Slh.Schedule

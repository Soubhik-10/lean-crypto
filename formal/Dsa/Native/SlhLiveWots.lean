module
public import Dsa.Native.SlhBatchSigning

@[expose] public section
namespace Dsa.Native.Slh.Live
open LeanCrypto Wire Engine
variable {n width : Nat}

/-- The inactive suffix of the index array retains its previous contents.
    Only slots below count may be read. -/
structure Slots where
  active : Nat → Nat
  count : Nat

def Slots.ids (q : Slots) := (List.range q.count).map q.active

def Slots.push (q : Slots) (j : Nat) : Slots :=
  ⟨fun k => if k = q.count then j else q.active k, q.count+1⟩

theorem pushed (q : Slots) (j : Nat) :
    (q.push j).ids = q.ids ++ [j] := by
  simp only [Slots.ids, Slots.push, List.range_succ, List.map_append, List.map_cons,
    List.map_nil, ite_true]
  congr 1
  exact List.map_congr_left fun i h => ite_eq_right (Nat.ne_of_lt (List.mem_range.mp h))

def compact (step : Nat → Nat) (q : Slots) (js : List Nat) :=
  js.foldl (fun r j => if step j < 15 then r.push j else r) q

theorem compact_eq (step : Nat → Nat) (q : Slots) (js : List Nat) :
    (compact step q js).ids = q.ids ++ js.filter (fun j => step j < 15) := by
  induction js generalizing q with
  | nil => simp [compact]
  | cons j js ih =>
    change (compact step (if step j < 15 then q.push j else q) js).ids = _
    by_cases lt : step j < 15 <;> simp [lt, ih, pushed]

/-- Each actual write to active[count] has an index below the allocation.
    The old suffix is never needed by compaction. -/
theorem compact_bound (width : Nat) (step : Nat → Nat) (q : Slots) (js : List Nat)
    (room : q.count + js.length ≤ width) :
    (compact step q js).count ≤ width ∧
      ∀ pre j post, js = pre ++ j :: post → (compact step q pre).count < width := by
  have le (xs : List Nat) : (compact step q xs).count ≤ q.count + xs.length := by
    have len := congrArg List.length (compact_eq step q xs)
    simp only [List.length_append, Slots.ids, List.length_map, List.length_range] at len
    rw [len]
    exact Nat.add_le_add_left (List.length_filter_le ..) _
  refine ⟨Nat.le_trans (le js) room, ?_⟩
  rintro pre j post rfl
  have := le pre
  simp only [List.length_append,List.length_cons] at room
  omega

structure Window (n : Nat) where
  nodes : Nat → Field n
  steps : Nat → Nat
  slots : Slots

variable (w : Wots (Field n)) (base : Nat)

def endAt (s : Window n) (j : Nat) :=
  w.walk (base+j) (s.steps j) 15 (s.nodes j)

/-- Before the next scan index, the queue is precisely the unfinished
    slots, in increasing order. In particular a retired slot cannot recur. -/
structure Ready (init s : Window n) (cursor : Nat) : Prop where
  queue : s.slots.ids = (List.range cursor).filter (fun j => s.steps j < 15)
  steps : ∀ j < 16, s.steps j ≤ 15
  value : ∀ j < 16, endAt w base s j = endAt w base init j
  untouched : ∀ j, cursor ≤ j → s.steps j = init.steps j ∧ s.nodes j = init.nodes j

theorem destinations {init s : Window n} {cursor : Nat} (ok : Ready w base init s cursor)
    (bound : cursor ≤ 16) :
    s.slots.ids.Nodup ∧ ∀ j ∈ s.slots.ids, j < 16 ∧ s.steps j < 15 := by
  rw [ok.queue]
  refine ⟨List.nodup_range.filter _,?_⟩
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
  exact fun j h => ⟨by omega,h.2⟩

theorem lane_index {init s : Window n} {cursor : Nat} (ok : Ready w base init s cursor)
    (bound : cursor ≤ 16) (full : s.slots.count = width) (i : Fin width) :
    let j := s.slots.active i
    j < 16 ∧ s.steps j < 15 ∧ s.slots.ids.idxOf j = i.val := by
  obtain ⟨unique,valid⟩ := destinations w base ok bound
  have inside : i.val < s.slots.ids.length := by simp [Slots.ids,full]
  have hit : s.slots.ids[i.val] = s.slots.active i := by simp [Slots.ids]
  dsimp only
  rw [← hit]
  exact ⟨(valid _ (List.getElem_mem ..)).1,(valid _ (List.getElem_mem ..)).2,
    unique.idxOf_getElem _ inside⟩

/-- One full issue takes a snapshot of the active lanes, writes the
    corresponding destinations, then refills the prefix with the survivors. -/
def issue (out : Window n → Nat → Field n) (s : Window n) : Window n :=
  let js := s.slots.ids
  let steps := fun j => if j ∈ js then s.steps j + 1 else s.steps j
  let nodes := fun j => if j ∈ js then out s j else s.nodes j
  ⟨nodes,steps,compact steps ⟨s.slots.active,0⟩ js⟩

variable (out : Window n → Nat → Field n)
  (lane : ∀ s : Window n, s.slots.count = width → ∀ j ∈ s.slots.ids,
    out s j = w.step (base+j) (s.steps j) (s.nodes j))

theorem active_next (s : Window n) :
    (issue out s).slots.ids = s.slots.ids.filter (fun j => s.steps j + 1 < 15) := by
  simp only [issue, compact_eq, show (Slots.mk s.slots.active 0).ids = [] from rfl, List.nil_append]
  apply List.filter_congr
  intro j hj
  simp [hj]

include lane in
theorem issued {init s : Window n} {cursor : Nat} (ok : Ready w base init s cursor)
    (bound : cursor ≤ 16) (full : s.slots.count = width) :
    Ready w base init (issue out s) cursor := by
  have live := (destinations w base ok bound).2
  constructor
  · rw [active_next,ok.queue,List.filter_filter]
    apply List.filter_congr
    intro j hj
    have small := List.mem_range.mp hj
    by_cases lt : s.steps j < 15 <;> simp [issue, ok.queue, lt, small]
  · intro j hj
    have a := ok.steps j hj
    simp only [issue]
    split
    · next mem => exact (live j mem).2
    · exact a
  · intro j hj
    rw [← ok.value j hj]
    by_cases mem : j ∈ s.slots.ids
    · simp only [endAt, issue, ite_eq_left mem, lane s full j mem]
      exact congrArg Prod.snd (Schedule.advance_eq w
        ⟨base+j,s.steps j,s.nodes j⟩ (live j mem).2)
    · simp [endAt,issue,mem]
  · intro j hj
    simpa [issue, ok.queue, Nat.not_lt.mpr hj] using ok.untouched j hj

def drain (width : Nat) : Nat → Window n → Window n
  | 0, s => s
  | k+1, s => if s.slots.count = width then drain width k (issue out s) else s

include lane in
theorem drained (pos : 0 < width) {init : Window n} {cursor : Nat} (bound : cursor ≤ 16)
    (fuel : Nat) (s : Window n) (ok : Ready w base init s cursor)
    (count : s.slots.count ≤ width) (enough : ∀ j ∈ s.slots.ids, 15 ≤ s.steps j + fuel) :
    Ready w base init (drain out width fuel s) cursor ∧
    (drain out width fuel s).slots.count < width := by
  induction fuel generalizing s with
  | zero =>
    refine ⟨ok,?_⟩
    have empty : s.slots.ids = [] := by
      apply List.eq_nil_iff_forall_not_mem.mpr
      intro j mem
      have := (destinations w base ok bound).2 j mem
      specialize enough j mem
      omega
    have zero : s.slots.count = 0 := by simpa [Slots.ids] using congrArg List.length empty
    simpa [drain,zero] using pos
  | succ k ih =>
    rw [drain]
    split
    · next full =>
      apply ih _ (issued w base out lane ok bound full)
      · exact (compact_bound width (issue out s).steps ⟨s.slots.active,0⟩ s.slots.ids
          (by simp [Slots.ids,full])).1
      · intro j mem
        rw [active_next] at mem
        have before := (List.mem_filter.mp mem).1
        simp only [issue, ite_eq_left before]
        specialize enough j before
        omega
    · exact ⟨ok,by omega⟩

def scan (width : Nat) (init : Window n) : Nat → Window n
  | 0 => init
  | i+1 =>
    let s := scan width init i
    if s.steps i = 15 then s
    else drain out width 15 { s with slots := s.slots.push i }

include lane in
theorem scanned (pos : 0 < width) (init : Window n) (start : init.slots.count = 0)
    (valid : ∀ j < 16, init.steps j ≤ 15) (i : Nat) (hi : i ≤ 16) :
    Ready w base init (scan out width init i) i ∧ (scan out width init i).slots.count < width := by
  induction i with
  | zero =>
    exact ⟨⟨by simp [scan, Slots.ids, start], valid, fun _ _ => rfl, fun _ _ => ⟨rfl,rfl⟩⟩,
      by simpa [scan,start] using pos⟩
  | succ i ih =>
    let s := scan out width init i
    obtain ⟨ok,space⟩ := ih (by omega)
    rw [scan]
    have tail := fun j (hj : i+1 ≤ j) => ok.untouched j (by omega)
    by_cases done : s.steps i = 15
    · rw [ite_eq_left done]
      refine ⟨⟨?_, ok.steps, ok.value, tail⟩, space⟩
      rw [ok.queue, List.range_succ]
      simp [s] at done
      simp [done]
    rw [ite_eq_right done]
    have lt : s.steps i < 15 := Nat.lt_of_le_of_ne (ok.steps i hi) done
    apply drained w base out lane pos hi
    · refine ⟨?_,ok.steps,ok.value,tail⟩
      simp only [pushed,ok.queue,List.range_succ,List.filter_append]
      simp [show (scan out width init i).steps i < 15 from lt]
    · exact space
    · intro j _
      omega

/-- The scalar cleanup visits only the unfinished prefix of active. Reading
    nodes in increasing slot order models the single flattened absorption. -/
def finish (s : Window n) :=
  (List.range 16).map fun j =>
    if j ∈ s.slots.ids then endAt w base s j else s.nodes j

theorem ordered {init s : Window n} (ok : Ready w base init s 16) :
    finish w base s = (List.range 16).map (endAt w base init) := by
  apply List.map_congr_left
  intro j hj
  have small := List.mem_range.mp hj
  rw [← ok.value j small]
  split
  · rfl
  · next h =>
    have done : s.steps j = 15 := by
      rw [ok.queue] at h
      simp [hj] at h
      exact Nat.le_antisymm (ok.steps _ small) h
    simp [endAt, Wots.walk, done]

open LeanCrypto.Shake
variable (π : State → State) (m : Batch.Machine width)
  (seed : Field n) (layer tree leaf : Nat)

/-- The same slot supplies the value, the absolute chain index and the
    current step. idxOf is the inverse of the unique scatter destination. -/
def packed (base : Nat) (s : Window n) (j : Nat) : Field n :=
  if valid : s.slots.count = width ∧ j ∈ s.slots.ids then
    let k : Fin width := ⟨s.slots.ids.idxOf j, by
      simpa [Slots.ids, valid.1] using List.idxOf_lt_length_of_mem valid.2⟩
    let slots := fun i : Fin width => s.slots.active i
    let addr := fun i => address layer tree RustSlhApi.wotsHash leaf
      (base + slots i) (s.steps (slots i))
    Batch.tweak π m (.packed seed addr (fun i => s.nodes (slots i)) none k)
  else s.nodes j

variable {p : SlhParams} (batch : Batch.Ordered p) (lanes : width = 2 ∨ width = 4)
  (ok : Batch.Contract m π)

include batch lanes ok in
theorem packed_eq (pk : Field p.n) (s : Window p.n) (full : s.slots.count = width)
    (j : Nat) (mem : j ∈ s.slots.ids) :
    packed π m pk layer tree leaf base s j =
      (wots (Batch.shake π) p.n [] pk.toList layer tree leaf).step (base+j) (s.steps j) (s.nodes j) := by
  have hit : s.slots.active (s.slots.ids.idxOf j) = j := by
    simpa only [Slots.ids, List.getElem_map, List.getElem_range] using
      List.getElem_idxOf (List.idxOf_lt_length_of_mem mem)
  simp only [packed,dite_eq_left (And.intro full mem),
    Batch.tweak_eq π m batch lanes ok,hit]
  simp [wots,node,Batch.rightBytes]

abbrev Tasks (n : Nat) := List (Nat × Field n)

def initial (jobs : Tasks n) : Window n :=
  let get := fun j => jobs.getD j (15,Vector.replicate n 0)
  ⟨fun j => (get j).2,fun j => (get j).1,⟨fun _ => 0,0⟩⟩

def ends (jobs : Tasks n) :=
  (jobs.zipIdx base).map fun pair => w.walk pair.2 pair.1.1 15 pair.1.2

def windows (pk : Field n) : Nat → Nat → Tasks n → Path n
  | 0, first, jobs => ends (wots (Batch.shake π) n [] pk.toList layer tree leaf) first jobs
  | k+1, first, jobs =>
    let init := initial (jobs.take 16)
    let s := scan (packed π m pk layer tree leaf first) width init 16
    finish (wots (Batch.shake π) n [] pk.toList layer tree leaf) first s ++
      windows pk k (first+16) (jobs.drop 16)

include batch lanes ok in
theorem windows_eq (pk : Field p.n) (k first : Nat) (jobs : Tasks p.n)
    (bound : 16*k ≤ jobs.length) (valid : ∀ x ∈ jobs, x.1 ≤ 15) :
    windows π m layer tree leaf pk k first jobs =
      ends (wots (Batch.shake π) p.n [] pk.toList layer tree leaf) first jobs := by
  let w := wots (Batch.shake π) p.n [] pk.toList layer tree leaf
  induction k generalizing first jobs with
  | zero => rfl
  | succ k ih =>
    have len : (jobs.take 16).length = 16 := by rw [List.length_take]; omega
    let init := initial (jobs.take 16)
    have initOk : ∀ j < 16, init.steps j ≤ 15 := by
      intro j hj
      have fits : j < (jobs.take 16).length := by omega
      simp only [init,initial,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fits,Option.getD_some]
      exact valid _ (List.mem_of_mem_take (List.getElem_mem ..))
    have ready := (scanned w first _ (packed_eq first π m layer tree leaf batch lanes ok pk)
      (by omega) init rfl initOk 16 (by decide)).1
    have step : (List.range 16).map (endAt w first init) = ends w first (jobs.take 16) := by
      apply List.ext_getElem
      · simp [ends,len]
      · intro j hj _
        simp only [List.length_map,List.length_range] at hj
        have fits : j < (jobs.take 16).length := by omega
        simp [ends,endAt,init,initial,List.getD_eq_getElem?_getD,List.getElem?_eq_getElem fits]
    rw [windows,ordered w first ready,step,ih _ _ (by simp; omega)
      (fun x hx => valid _ (List.mem_of_mem_drop hx))]
    unfold ends
    rw [← List.map_append, show first+16 = first+(jobs.take 16).length by rw [len],
      ← List.zipIdx_append, List.take_append_drop]

theorem checksum_tail (sig : Path n) (size : n = 16 ∨ n = 32)
    (len : sig.length = 2*n+3) :
    sig.length/16*16 = 2*n ∧ (sig.drop (sig.length/16*16)).length = 3 := by
  have cut := (Batch.tails (w := 2) size (.inl rfl)).2.2
  rw [List.length_drop,len,cut]
  exact ⟨rfl,by omega⟩

def recover (simd : Bool) (pk : Field n) (msg : Field n) (sig : Path n) :=
  let tasks := (digits msg.toList).zip sig
  let count := if simd then sig.length / 16 else 0
  let nodes := windows π m layer tree leaf pk count 0 tasks
  (wots (Batch.shake π) n [] pk.toList layer tree leaf).finish nodes

include batch lanes in
theorem recover_eq (simd : Bool) (machine : simd → Batch.Contract m π)
    (pk msg : Field p.n) (sig : Path p.n)
    (size : p.n = 16 ∨ p.n = 32) (len : sig.length = 2*p.n+3) :
    recover π m layer tree leaf simd pk msg sig =
      (wots (Batch.shake π) p.n [] pk.toList layer tree leaf).recover msg.toList sig := by
  let w := wots (Batch.shake π) p.n [] pk.toList layer tree leaf
  have spec := digits_spec msg.toList (by rw [msg.length_toList]; omega)
  have count : (digits msg.toList).length = 2*p.n+3 := by
    simpa using spec.1
  have valid : ∀ x ∈ (digits msg.toList).zip sig, x.1 ≤ 15 :=
    fun x hx => spec.2.2.1 _ (List.of_mem_zip hx).1
  have order (ds : List Nat) (xs : Path p.n) (start : Nat) :
      ends w start (ds.zip xs) =
        List.zipWith (fun d x => w.walk d.2 d.1 15 x) (ds.zipIdx start) xs := by
    induction ds generalizing start xs with
    | nil => rfl
    | cons d rest ih =>
      cases xs with
      | nil => rfl
      | cons x xs => exact congrArg (List.cons (w.walk start d 15 x)) (ih xs (start+1))
  simp only [recover]
  cases simd with
  | false =>
    rw [ite_eq_right (by decide : ¬ false = true),windows,order]
    rfl
  | true =>
    rw [ite_eq_left rfl, windows_eq π m layer tree leaf batch lanes (machine rfl) _ _ _ _
      (by simp [len,count]; omega) valid,order]
    rfl

end Dsa.Native.Slh.Live

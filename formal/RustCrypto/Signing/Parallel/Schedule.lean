module
public import Aeneas
@[expose] public section

namespace RustCrypto.ParallelSchedule

/- The executor contract is indexed pure results and completed jobs before return.
These lemmas prove its functional scheduling consequences, not the thread runtime. -/

def writeTask {ι α : Type} [DecidableEq ι] (task state : ι → α) (i : ι) : ι → α :=
  fun j => if j = i then task i else state j

def runIndexed {ι α : Type} [DecidableEq ι] (task : ι → α) :
    (ι → α) → List ι → (ι → α)
  | state, [] => state
  | state, i :: rest => runIndexed task (writeTask task state i) rest

theorem writeTask_commute {ι α : Type} [DecidableEq ι] (task state : ι → α)
    (i j : ι) (distinct : i ≠ j) :
    writeTask task (writeTask task state i) j =
      writeTask task (writeTask task state j) i := by
  funext k
  by_cases hi : k = i
  · subst k
    simp [writeTask, distinct]
  · by_cases hj : k = j
    · subst k
      simp [writeTask, hi]
    · simp [writeTask, hi, hj]

theorem runIndexed_apply {ι α : Type} [DecidableEq ι] (task state : ι → α)
    (jobs : List ι) (i : ι) :
    runIndexed task state jobs i = if i ∈ jobs then task i else state i := by
  induction jobs generalizing state with
  | nil => simp [runIndexed]
  | cons j rest ih =>
      simp only [runIndexed, ih, List.mem_cons]
      by_cases member : i ∈ rest
      · simp [member]
      · by_cases same : i = j
        · subst i
          simp [member, writeTask]
        · simp [member, same, writeTask]

theorem runIndexed_eq_of_coverage {ι α : Type} [DecidableEq ι] (task state : ι → α)
    (jobs : List ι) (covers : ∀ i, i ∈ jobs) :
    runIndexed task state jobs = task := by
  funext i
  simp [runIndexed_apply, covers i]

theorem runIndexed_order_independent {ι α : Type} [DecidableEq ι]
    (task state : ι → α) (left right : List ι)
    (sameJobs : ∀ i, i ∈ left ↔ i ∈ right) :
    runIndexed task state left = runIndexed task state right := by
  funext i
  simp only [runIndexed_apply, sameJobs i]

def firstSuccess {ι α : Type} (attempt : ι → Option α) : List ι → Option (ι × α)
  | [] => none
  | i :: rest =>
      match attempt i with
      | some value => some (i, value)
      | none => firstSuccess attempt rest

def windowSearch {ι α : Type} (attempt : ι → Option α) :
    List (List ι) → Option (ι × α)
  | [] => none
  | window :: rest =>
      match firstSuccess attempt window with
      | some result => some result
      | none => windowSearch attempt rest

theorem firstSuccess_append {ι α : Type} (attempt : ι → Option α) (left right : List ι) :
    firstSuccess attempt (left ++ right) =
      match firstSuccess attempt left with
      | some result => some result
      | none => firstSuccess attempt right := by
  induction left with
  | nil => rfl
  | cons i rest ih =>
      cases found : attempt i with
      | none => simpa [firstSuccess, found] using ih
      | some value => simp [firstSuccess, found]

theorem windowSearch_flatten {ι α : Type} (attempt : ι → Option α)
    (windows : List (List ι)) :
    windowSearch attempt windows = firstSuccess attempt windows.flatten := by
  induction windows with
  | nil => rfl
  | cons window rest ih =>
      simp only [windowSearch, List.flatten_cons, firstSuccess_append]
      cases firstSuccess attempt window <;> simp_all

theorem firstSuccess_none_iff {ι α : Type} (attempt : ι → Option α) (inputs : List ι) :
    firstSuccess attempt inputs = none ↔ ∀ i ∈ inputs, attempt i = none := by
  induction inputs with
  | nil => simp [firstSuccess]
  | cons i rest ih =>
      cases found : attempt i with
      | none => simp [firstSuccess, found, ih]
      | some value => simp [firstSuccess, found]

theorem windowSearch_none_iff {ι α : Type} (attempt : ι → Option α)
    (windows : List (List ι)) :
    windowSearch attempt windows = none ↔ ∀ i ∈ windows.flatten, attempt i = none := by
  rw [windowSearch_flatten, firstSuccess_none_iff]

theorem firstSuccess_some_iff {ι α : Type} (attempt : ι → Option α)
    (inputs : List ι) (i : ι) (value : α) :
    firstSuccess attempt inputs = some (i, value) ↔
      ∃ before after, inputs = before ++ i :: after ∧
        (∀ j ∈ before, attempt j = none) ∧ attempt i = some value := by
  induction inputs with
  | nil => simp [firstSuccess]
  | cons j rest ih =>
      constructor
      · intro found
        cases atHead : attempt j with
        | none =>
            have tail : firstSuccess attempt rest = some (i, value) := by
              simpa [firstSuccess, atHead] using found
            obtain ⟨before, after, rfl, misses, hit⟩ := ih.mp tail
            exact ⟨j :: before, after, rfl, by simpa using And.intro atHead misses, hit⟩
        | some result =>
            have eq : (j, result) = (i, value) := by
              simpa [firstSuccess, atHead] using found
            cases eq
            exact ⟨[], rest, rfl, by simp, atHead⟩
      · rintro ⟨before, after, eq, misses, hit⟩
        cases before with
        | nil =>
            simp only [List.nil_append, List.cons.injEq] at eq
            obtain ⟨rfl, rfl⟩ := eq
            simp [firstSuccess, hit]
        | cons head prior =>
            simp only [List.cons_append, List.cons.injEq] at eq
            obtain ⟨rfl, rfl⟩ := eq
            have miss : attempt j = none := misses j (by simp)
            have tailMisses : ∀ k ∈ prior, attempt k = none := by
              intro k member
              exact misses k (by simp [member])
            have tail := ih.mpr ⟨prior, after, rfl, tailMisses, hit⟩
            simpa [firstSuccess, miss] using tail

theorem orderedWindows_search {ι α : Type} (attempt : ι → Option α)
    (inputs : List ι) (windows : List (List ι)) (covers : windows.flatten = inputs) :
    windowSearch attempt windows = firstSuccess attempt inputs := by
  rw [windowSearch_flatten, covers]

theorem scheduledWindows_search {ι α : Type} [DecidableEq ι]
    (attempt initial : ι → Option α) (completionOrder : List ι)
    (covers : ∀ i, i ∈ completionOrder) (windows : List (List ι)) :
    windowSearch (runIndexed attempt initial completionOrder) windows =
      firstSuccess attempt windows.flatten := by
  rw [runIndexed_eq_of_coverage attempt initial completionOrder covers, windowSearch_flatten]

theorem sibling_stays_in_chunk (target height level : Nat) (below : level < height) :
    ((target / 2 ^ level) ^^^ 1) / 2 ^ (height - level) = target / 2 ^ height := by
  have exponents : level + (height - level) = height := by omega
  have oneSmall : 1 < 2 ^ (height - level) := by
    have powerBound : 2 ^ 1 ≤ 2 ^ (height - level) :=
      Nat.pow_le_pow_right (by decide) (by omega)
    omega
  rw [Nat.xor_div_two_pow, Nat.div_div_eq_div_mul, ←Nat.pow_add, exponents,
    Nat.div_eq_of_lt oneSmall]
  simp

end RustCrypto.ParallelSchedule

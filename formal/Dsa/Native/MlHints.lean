module

public import LeanCrypto.Bytes

@[expose] public section
namespace Dsa.Native.MlHints
open LeanCrypto

/-- The same local comparison as `windows(2).all(...)` in `verify`. -/
def increasing : Bytes → Bool
  | a :: b :: xs => decide (a.toNat < b.toNat) && increasing (b :: xs)
  | _ => true

/-- Adjacent comparisons suffice for strict order and exclude duplicates. -/
theorem increasing_iff (xs : Bytes) :
    increasing xs = true ↔ xs.Pairwise (fun a b => a.toNat < b.toNat) := by
  induction xs with
  | nil => simp [increasing]
  | cons a xs ih =>
    cases xs with
    | nil => simp [increasing]
    | cons b xs =>
      rw [increasing, Bool.and_eq_true, decide_eq_true_eq, ih]
      constructor
      · rintro ⟨hab, htail⟩
        refine List.pairwise_cons.mpr ⟨?_, htail⟩
        intro c hc
        simp only [List.mem_cons] at hc
        rcases hc with rfl | hc
        · exact hab
        · exact Nat.lt_trans hab ((List.pairwise_cons.mp htail).1 _ hc)
      · intro h
        obtain ⟨ha, ht⟩ := List.pairwise_cons.mp h
        exact ⟨ha _ (by simp), ht⟩

/-- The verifier uses the previous cumulative count as the next slice start.
The supplied positions slice has length ω, checked by the outer signature split. -/
def parseRows (positions : Bytes) : Nat → Bytes → Option (List Bytes)
  | start, [] =>
    if (positions.drop start).all (· == 0) then some [] else none
  | start, count :: counts =>
    let endPos := count.toNat
    let row := (positions.drop start).take (endPos - start)
    if endPos < start ∨ endPos > positions.length then none
    else if increasing row then (parseRows positions endPos counts).map (List.cons row)
    else none

/-- The FIPS 204 hint encoding has one strictly increasing slice per
cumulative count, and every unused slot is zero. -/
inductive Layout (positions : Bytes) : Nat → Bytes → List Bytes → Prop where
  | done (start : Nat) (zero : ∀ b ∈ positions.drop start, b = 0) :
    Layout positions start [] []
  | row {start : Nat} {count : UInt8} {counts : Bytes} {rows : List Bytes}
      (monotone : start ≤ count.toNat) (fits : count.toNat ≤ positions.length)
      (strict : ((positions.drop start).take (count.toNat - start)).Pairwise
        (fun a b => a.toNat < b.toNat))
      (tail : Layout positions count.toNat counts rows) :
      Layout positions start (count :: counts)
        (((positions.drop start).take (count.toNat - start)) :: rows)

/-- Exact acceptance criterion for the native canonicality checks. -/
theorem parse_iff {positions counts : Bytes} {start : Nat} {rows : List Bytes} :
    parseRows positions start counts = some rows ↔ Layout positions start counts rows := by
  induction counts generalizing start rows with
  | nil =>
    by_cases hz : ∀ b ∈ positions.drop start, b = 0
    · have hb : (positions.drop start).all (· == 0) = true := by
        simpa [List.all_eq_true] using hz
      simp only [parseRows, hb, ite_true, Option.some.injEq]
      constructor
      · rintro rfl
        exact .done _ hz
      · intro h
        cases h
        rfl
    · have hb : (positions.drop start).all (· == 0) ≠ true := by
        simpa [List.all_eq_true] using hz
      simp only [parseRows, ite_eq_right hb]
      constructor
      · intro h
        contradiction
      · intro h
        cases h with
        | done _ h => exact (hz h).elim
  | cons count counts ih =>
    let row := (positions.drop start).take (count.toNat - start)
    change (if count.toNat < start ∨ count.toNat > positions.length then none
      else if increasing row then (parseRows positions count.toNat counts).map (List.cons row)
      else none) = some rows ↔ _
    constructor
    · intro h
      split at h
      · contradiction
      · rename_i bounds
        split at h
        · rename_i sorted
          obtain ⟨tail, parsed, eq⟩ := Option.map_eq_some_iff.mp h
          subst rows
          exact .row (by omega) (by omega) ((increasing_iff _).mp sorted) (ih.mp parsed)
        · contradiction
    · intro h
      cases h with
      | row monotone fits sorted tail =>
        rw [ite_eq_right (by omega), ite_eq_left ((increasing_iff _).mpr sorted)]
        exact Option.map_eq_some_iff.mpr ⟨_, ih.mpr tail, rfl⟩

/-- Accepted hints cover exactly the parsed rows followed by zero padding.
Consequently no used position is in the ignored suffix. -/
theorem canonical_payload {positions counts : Bytes} {start : Nat} {rows : List Bytes}
    (ok : parseRows positions start counts = some rows) :
    positions.drop start =
      rows.flatten ++ List.replicate ((positions.drop start).length - rows.flatten.length) 0 := by
  have lay := parse_iff.mp ok
  clear ok
  induction lay with
  | done _ hz => simpa using List.eq_replicate_of_mem hz
  | @row start count counts rows monotone fits sorted tail ih =>
    let slice := (positions.drop start).take (count.toNat - start)
    let rest := positions.drop count.toNat
    have hdrop : (positions.drop start).drop (count.toNat - start) = rest := by
      rw [List.drop_drop, Nat.add_sub_of_le monotone]
    have eq : slice ++ rest = positions.drop start := by
      rw [← hdrop]
      exact List.take_append_drop _ _
    have len := congrArg List.length eq
    simp only [List.length_append] at len
    simp only [List.flatten_cons, List.length_append]
    change positions.drop start = (slice ++ rows.flatten) ++
      List.replicate ((positions.drop start).length - (slice.length + rows.flatten.length)) 0
    have plen : (positions.drop start).length - (slice.length + rows.flatten.length) =
        rest.length - rows.flatten.length := by omega
    rw [plen, List.append_assoc, ← ih]
    exact eq.symm

end Dsa.Native.MlHints

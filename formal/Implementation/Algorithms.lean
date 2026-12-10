module
public import Statement.LeanSphincs
@[expose] public section

/-! Rust-shaped Lean descriptions: functional equalities only, not proofs about compiled
Rust or security transfers. Reordered computation uses a fixed stateless permutation. -/
namespace Implementation
open HashSig (WinternitzDigit ChainStep littleEndianBytes)
open HashSig.OverPermutation (sequenceFin)
open Sphincs

/-- Sequencing a pure finite family in the identity monad preserves every index. -/
theorem sequenceFin_id {α : Type} {n : Nat} (f : Fin n → α) :
    sequenceFin (m := Id) f = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    change (if h : i.val = 0 then f 0 else
      (sequenceFin (m := Id) (fun j : Fin n => f j.succ)) ⟨i.val-1, by omega⟩) = f i
    rw [ih]
    split
    · next h => exact congrArg f (Fin.ext h.symm)
    · next h =>
        apply congrArg f
        apply Fin.ext
        change i.val - 1 + 1 = i.val
        omega


/-- The tree and leaf that successive divisions select at each deployed layer. -/
def indexBefore (index : Nat) (layer : Fin 3) : Nat :=
  [index, index / 32, index / 32 / 32][layer.val]!

theorem indexBefore_eq (idx : Nat) (l : Fin 3) :
    indexBefore idx l = idx / 2 ^ (layerHeights.take l.val).sum := by
  rcases l with ⟨l,h⟩
  have cases : l = 0 ∨ l = 1 ∨ l = 2 := by omega
  rcases cases with rfl | rfl | rfl <;> simp [indexBefore,layerHeights,Nat.div_div_eq_div_mul]

theorem layer_indices (idx : Nat) (l : Fin 3) :
    let h := layerHeights.getD l.val 0
    (indexBefore idx l / 2 ^ h, indexBefore idx l % 2 ^ h) = position idx l.val := by
  rw [indexBefore_eq]
  rfl

/-- In a step-major WOTS window a lane advances only after its digit has been reached. -/
def scheduledEnd {α : Type} (hash : α → Nat → α) (digit steps : Nat) (value : α) :=
  (List.range steps).foldl (fun v s => if digit ≤ s then hash v s else v) value

theorem scheduledEnds_eq_walkChain {α : Type} (hash : α → Nat → α) (digit steps : Nat) (value : α) :
    scheduledEnd hash digit steps value = (List.range' digit (steps - digit)).foldl hash value := by
  induction steps with
  | zero => simp [scheduledEnd]
  | succ steps ih =>
    unfold scheduledEnd at *
    rw [List.range_succ,List.foldl_append]
    by_cases h : digit ≤ steps
    · have hn : steps + 1 - digit = (steps - digit) + 1 := by omega
      rw [hn,List.range'_concat]
      simp [List.foldl_append,h,ih,Nat.add_sub_of_le h]
    · have h0 : steps - digit = 0 := by omega
      have h1 : steps + 1 - digit = 0 := by omega
      simp [h,h0,h1,ih]

theorem scheduledEnds_eq_recoverChain (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (P : Bytes) (layer tree leaf i digit : Nat) (value : Bytes) :
    scheduledEnd (fun v j => tweakableHash (m := Id) π P (address layer tree AddressType.chain leaf i j) v)
      digit 15 value = chain (m := Id) π P layer tree leaf i value digit 15 := by
  rw [scheduledEnds_eq_walkChain]
  exact List.foldl_eq_foldlM ..

/-- Least-counter search, retaining bounded exhaustion as an ordinary result. -/
def search {α : Type} (encode : Nat → Option α) : Nat → Nat → Option (Nat × α)
  | 0, _ => none
  | attempts + 1, start =>
    match encode start with
    | some value => some (start, value)
    | none => search encode attempts (start + 1)

theorem search_none_iff {α : Type} (encode : Nat → Option α) (attempts start : Nat) :
    search encode attempts start = none ↔
      ∀ c, start ≤ c → c < start + attempts → encode c = none := by
  induction attempts generalizing start with
  | zero =>
    simp only [search, Nat.add_zero]
    constructor
    · intro _ c hlo hhi; omega
    · intro _; trivial
  | succ attempts ih =>
    simp only [search]
    cases h : encode start with
    | none =>
      rw [ih]
      constructor
      · intro hs c hlo hhi
        by_cases hc : c = start
        · simpa [hc] using h
        · exact hs c (by omega) (by omega)
      · intro hs c hlo hhi
        exact hs c (by omega) (by omega)
    | some value =>
      constructor
      · simp
      · intro hs
        have := hs start (Nat.le_refl _) (by omega)
        simp [h] at this

theorem search_some_spec {α : Type} (encode : Nat → Option α) (attempts start c : Nat)
    (value : α) (h : search encode attempts start = some (c, value)) :
    start ≤ c ∧ c < start + attempts ∧ encode c = some value ∧
      ∀ before, start ≤ before → before < c → encode before = none := by
  induction attempts generalizing start with
  | zero => simp [search] at h
  | succ attempts ih =>
    simp only [search] at h
    cases he : encode start with
    | some found =>
      simp [he] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨Nat.le_refl _, by omega, he, by intros; omega⟩
    | none =>
      simp only [he] at h
      obtain ⟨hlo, hhi, hv, hleast⟩ := ih (start + 1) h
      refine ⟨by omega, by omega, hv, ?_⟩
      intro before hb hc
      by_cases heq : before = start
      · simpa [heq] using he
      · exact hleast before (by omega) hc

/-- At the actual production limit a successful counter cannot wrap; failure is possible. -/
theorem search_counter_no_wrap {α : Type} (encode : Nat → Option α) (c : Nat) (value : α)
    (h : search encode attemptLimit 0 = some (c, value)) :
    c < 2 ^ 32 ∧ (BitVec.ofNat 32 c).toNat = c := by
  have hc := (search_some_spec encode attemptLimit 0 c value h).2.1
  refine ⟨hc, ?_⟩
  change c % 2 ^ 32 = c
  exact Nat.mod_eq_of_lt hc

theorem search_eq_wotsCounter
    (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (P : Bytes) (layer tree leaf : Nat) (M : Bytes) (attempts start : Nat) :
    search (fun c => let ds := digits (m := Id) π P layer tree leaf M (bigEndian 4 c)
      if ds.sum = targetSum then some ds else none) attempts start =
      wotsCounter (m := Id) π P layer tree leaf M attempts start := by
  induction attempts generalizing start with
  | zero => rfl
  | succ n ih =>
    simp only [search,wotsCounter,Bind.bind,Pure.pure]
    by_cases h : (digits (m := Id) π P layer tree leaf M (bigEndian 4 start)).sum = targetSum <;> simp [h,ih]

/-- Bounded signing retains the release's chain construction and counter encoding. -/
def wotsSignWithLimit (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) (limit : Nat) : Option Bytes := do
  let (c,x) ← wotsCounter (m := Id) π P layer tree leaf M limit 0
  let starts := wotsSecrets (m := Id) π P S layer tree leaf
  let values := starts.zipIdx.mapM (m := Id) fun (start,i) => chain (m := Id) π P layer tree leaf i start 0 (x.getD i 0)
  return bigEndian 4 c ++ values.flatten

theorem wotsSignWithLimit_default (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (P S : Bytes) (layer tree leaf : Nat) (M : Bytes) :
    wotsSignWithLimit π P S layer tree leaf M attemptLimit = wotsSign (m := Id) π P S layer tree leaf M := by
  unfold wotsSignWithLimit wotsSign
  simp only [Bind.bind,Pure.pure]
  cases wotsCounter (m := Id) π P layer tree leaf M attemptLimit 0 with
  | none => rfl
  | some p =>
    obtain ⟨c,x⟩ := p
    rfl

def digitsOfHash (hash : Bytes) : List Nat :=
  (List.range chainCount).map fun i => toNat hash / 2 ^ (256 - 4 * (i + 1)) % 16

theorem digits_eq (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (P : Bytes) (l t e : Nat) (M counter : Bytes) :
    digits (m := Id) π P l t e M counter =
      digitsOfHash (keccak (m := Id) π (P ++ address l t AddressType.encoding e ++ M ++ counter)) := rfl

def digestFields (hash : Bytes) : Nat × List Nat :=
  let bits := toNat (hash.take 20)
  (toNat ((hash.drop 20).take 3) % 2^23 * 32 + (hash.getD 23 0).toNat % 32,
   (List.range forsTreeCount).map fun c => bits / 2 ^ (160 - forsTreeHeight * (c + 1)) % 2 ^ forsTreeHeight)

theorem messageDigest_eq (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (R P root M : Bytes) : messageDigest (m := Id) π R P root M =
      digestFields (keccak (m := Id) π (messageDigestInput R P root M)) := rfl

end Implementation

module
public import Scheme.Spec
public import Spec.Schemes.LeanSphincs
@[expose] public section

namespace V160
open OracleComp OracleSpec leanSphincs HashSig

/-- Fixed-permutation semantics. None of the deterministic algorithms below
    query coins or the inverse direction. -/
def answer : QueryImpl Model.RandomPermutationOracles Id
  | .inl _ => ⟨0, Nat.zero_lt_succ _⟩
  | .inr (.forward s) => LeanVM.Semantics.keccakF1600 s
  | .inr (.inverse s) => s

def run {α : Type} (x : Spec.Perm α) : α := evalWithAnswerFn answer x

theorem run_bind {α β : Type} (x : Spec.Perm α) (f : α → Spec.Perm β) :
    run (x >>= f) = run (f (run x)) := evalWithAnswerFn_bind _ _ _

theorem run_pure {α : Type} (x : α) : run (pure x) = x := rfl

theorem run_map {α β : Type} (f : α → β) (x : Spec.Perm α) :
    run (f <$> x) = f (run x) := by
  rw [map_eq_bind_pure_comp, run_bind]; rfl

theorem run_mapM {α β : Type} (f : α → Spec.Perm β) (xs : List α) :
    run (xs.mapM f) = xs.map (fun x => run (f x)) := by
  induction xs with
  | nil => rfl
  | cons x xs ih => simp only [List.mapM_cons, run_bind, run_pure, List.map_cons, ih]

theorem run_foldlM {α β : Type} (f : β → α → Spec.Perm β) (init : β) (xs : List α) :
    run (xs.foldlM f init) = xs.foldl (fun s x => run (f s x)) init := by
  induction xs generalizing init with
  | nil => rfl
  | cons x xs ih => rw [List.foldlM_cons, run_bind, ih, List.foldl_cons]

open LeanVM.Protocol.KeccakHash in
private theorem absorb (n : Nat) (s : Model.KeccakState) (data : Bytes) :
    run (Keccak.absorbWith Model.queryPermutation Keccak.padFirst n s data) =
      (absorbWith (m := Id) LeanVM.Semantics.keccakF1600 n s data).run := by
  induction n generalizing s data with
  | zero => rfl
  | succ n ih =>
    rw [Keccak.absorbWith, run_bind, ih, absorbWith]
    rfl

theorem run_hash (x : Bytes) : run (Spec.keccak256 x) = keccak x := by
  rw [Spec.keccak256, run_map, Keccak.keccak256With, run_bind, absorb, run_pure]
  rfl

theorem keccak_length (x : Bytes) : (keccak x).length = 32 := by
  simp [keccak, LeanVM.Protocol.KeccakHash.digestBytes, List.length_flatMap,
    LeanVM.Protocol.KeccakHash.wordBytes]

theorem run_th (P A x : Bytes) : run (Spec.th P A x) = th P A x := by
  rw [Spec.th, run_map, run_hash]
  rfl

theorem run_climb (node : Nat → Nat → Bytes → Spec.Perm Bytes)
    (v : Bytes) (i : Nat) (path : List Bytes) :
    run (Spec.climb node v i path) = climb (fun z j b => run (node z j b)) v i path := by
  rw [Spec.climb, run_foldlM]
  rfl

theorem run_chain (P : Bytes) (l t k j : Nat) (x : Bytes) (a b : Nat) :
    run (Spec.chain P l t k j x a b) = chain P l t k j x a b := by
  simp only [Spec.chain, run_foldlM, run_th]
  rfl

end V160

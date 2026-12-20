module

public import LeanCrypto.Merkle

@[expose] public section
namespace Dsa.Native.Slh.Tree
open LeanCrypto.Merkle

/-- Logical slots of algorithm/tree.rs. Only levels 0..height are used.
The contents before the first leaf are arbitrary. -/
structure State (Node : Type) where
  stack : Nat → Node
  auth : Nat → Node

variable {Node : Type} (leaf : Nat → Node) (parent : Nat → Nat → Node × Node → Node)
  (target : Nat) (keep : Bool)

def store (s : State Node) (level : Nat) (v : Node) : State Node :=
  {s with stack := fun j => if j = level then v else s.stack j}

def record (s : State Node) (level index : Nat) (left right : Node) : State Node :=
  {s with auth := fun j =>
    if keep ∧ j = level ∧ index = target / 2^(level+1) then
      if target / 2^level % 2 = 0 then right else left
    else s.auth j}

/-- The inner while loop. Remaining height bounds the number of merges even
for the rightmost tree of a FORS forest, whose root index can be odd. -/
def push : Nat → Nat → Nat → Node → State Node → State Node
  | 0, level, _, v, s => store s level v
  | fuel+1, level, i, v, s =>
    if i % 2 = 1 then
      push fuel (level+1) (i/2) (parent (level+1) (i/2) (s.stack level, v))
        (record target keep s level (i/2) (s.stack level) v)
    else store s level v

def sweep (height size block : Nat) (s : State Node) : State Node :=
  (List.range' (block * 2^size) (2^size)).foldl
    (fun st i => push parent target keep height 0 i (leaf i) st) s

/-- State just before pushing a complete subtree at its own height. -/
private def below : Nat → Nat → State Node → State Node
  | 0, _, s => s
  | h+1, i, s =>
    let left := node leaf Prod.mk parent h (2*i)
    let right := node leaf Prod.mk parent h (2*i+1)
    let mid := store (below h (2*i) s) h left
    record target keep (below h (2*i+1) mid) h i left right

private theorem higher (h i j : Nat) (s : State Node) (ge : h ≤ j) :
    (below leaf parent target keep h i s).stack j = s.stack j := by
  induction h generalizing i s with
  | zero => rfl
  | succ h ih =>
    simp only [below, record]
    rw [ih _ _ (by omega)]
    simp only [store, ite_eq_right (show j ≠ h by omega)]
    exact ih _ _ (by omega)

/-- The iterative leaf loop simulates a left-to-right traversal. A completed
left subtree survives the entire right traversal in stack[h]. -/
private theorem aligned (h extra i : Nat) (s : State Node) :
    sweep leaf parent target keep (h+extra) h i s =
      push parent target keep extra h i (node leaf Prod.mk parent h i)
        (below leaf parent target keep h i s) := by
  induction h generalizing i extra s with
  | zero => simp [sweep, node, below]
  | succ h ih =>
    have split :
        List.range' (i * 2^(h+1)) (2^(h+1)) =
          List.range' (2*i * 2^h) (2^h) ++ List.range' ((2*i+1) * 2^h) (2^h) := by
      rw [Nat.add_mul, Nat.one_mul, List.range'_append_1, Nat.pow_succ]
      rw [Nat.mul_comm (2^h) 2, ← Nat.mul_assoc, Nat.mul_comm i 2, Nat.two_mul (2^h)]
    have cap : h+1+extra = h+(extra+1) := by omega
    rw [sweep, split, List.foldl_append, cap]
    change sweep leaf parent target keep _ h (2*i+1)
      (sweep leaf parent target keep _ h (2*i) s) = _
    rw [ih, ih]
    simp only [push, show (2*i+1)%2 = 1 by omega, ite_true, show (2*i+1)/2 = i by omega,
      show (2*i)%2 ≠ 1 by omega, ite_false, higher leaf parent target keep h _ h _ (Nat.le_refl h)]
    simp [store, below, node]

private theorem sibling (h i : Nat) (hit : i = target / 2^(h+1)) :
    (if target / 2^h % 2 = 0 then node leaf Prod.mk parent h (2*i+1)
     else node leaf Prod.mk parent h (2*i)) =
    node leaf Prod.mk parent h (siblingIndex target h) := by
  rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at hit
  let x := target / 2^h
  have high : (x ^^^ 1) / 2 = x / 2 := by simp [Nat.xor_div_two]
  have low : (x ^^^ 1) % 2 = 1 ↔ x % 2 ≠ 1 := by simp
  have even : x % 2 = 0 → x ^^^ 1 = 2 * (x / 2) + 1 := by omega
  have odd : x % 2 ≠ 0 → x ^^^ 1 = 2 * (x / 2) := by omega
  subst i
  unfold siblingIndex
  split
  · next h => rw [even h]
  · next h => rw [odd h]

private theorem captured (h i j : Nat) (s : State Node) :
    (below leaf parent target keep h i s).auth j =
      if keep ∧ j < h ∧ i = target / 2^h then
        node leaf Prod.mk parent j (siblingIndex target j)
      else s.auth j := by
  induction h generalizing i s with
  | zero => simp [below]
  | succ h ih =>
    simp only [below, record, ih, store]
    by_cases eq : j = h
    · subst j
      by_cases hit : i = target / 2^(h+1)
      · simp [hit, sibling leaf parent target h _ rfl]
      · simp [hit]
    · simp only [eq, false_and, and_false, ite_false]
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
      generalize target / 2^h = t
      by_cases flag : keep = true
      · simp only [flag, true_and]
        repeat first | rfl | omega | split
      · simp [flag]

/-- The callback saving the FORS secret or WOTS signature runs on the
target exactly once because the leaf range contains it without duplicates. -/
theorem visits_target (height : Nat) :
    let indices := List.range' ((target / 2^height) * 2^height) (2^height)
    target ∈ indices ∧ indices.Nodup :=
  ⟨List.mem_range'_1.mpr ⟨Nat.div_mul_le_self _ _, Nat.lt_div_mul_add (Nat.two_pow_pos _)⟩,
    List.nodup_range'⟩

/-- Block numbers are global for FORS. XMSS uses block zero.
The actual stack root and every selected path entry agree with the same tree. -/
theorem build (height : Nat) (s : State Node) :
    let block := target / 2^height
    let built := sweep leaf parent target keep height height block s
    built.stack height = node leaf Prod.mk parent height block ∧
    ∀ j < height, built.auth j = if keep then node leaf Prod.mk parent j (siblingIndex target j)
      else s.auth j := by
  dsimp only
  rw [show sweep leaf parent target keep height height _ s = _ from
    aligned leaf parent target keep height 0 _ s]
  simp only [push, store, ite_true]
  exact ⟨trivial, fun j hj => by rw [captured]; simp [hj]⟩

/-- Verification folds exactly the siblings written by the iterative signer. -/
theorem build_climb (height : Nat) (s : State Node) :
    let built := sweep leaf parent target true height height (target / 2^height) s
    climb Prod.mk parent (leaf target) target ((List.range height).map built.auth) =
      built.stack height := by
  obtain ⟨root, path⟩ := build leaf parent target true height s
  dsimp only at root path ⊢
  rw [root, ← climb_path leaf Prod.mk parent target height]
  congr 1
  exact List.map_congr_left fun j hj => by rw [path j (List.mem_range.mp hj)]; rfl

end Dsa.Native.Slh.Tree
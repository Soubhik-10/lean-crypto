module
public import V160.Verify
import LeanCrypto.Bytes
import LeanCrypto.Merkle
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.chain
  Spec.randomizer Spec.forsSign Spec.position Spec.secrets Spec.wotsCounter Spec.wotsSign
  Spec.wotsPkFromSig Spec.signLayer Spec.verifyLayer Spec.ATTEMPTS
set_option maxHeartbeats 500000

def Fixed (n : Nat) (xs : List Bytes) := ∀ x ∈ xs, x.length = n

theorem Fixed.length {xs : List Bytes} {n : Nat} (h : Fixed n xs) :
    xs.flatten.length = n * xs.length :=
  LeanCrypto.fields_length xs n h

theorem take_field {a : Bytes} {n : Nat} (h : a.length = n) (b : Bytes) :
    (a ++ b).take n = a := h ▸ List.take_left

theorem drop_field {a : Bytes} {n : Nat} (h : a.length = n) (b : Bytes) :
    (a ++ b).drop n = b := h ▸ List.drop_left

theorem Fixed.decode {xs : List Bytes} {n : Nat} (h : Fixed n xs) (hn : 0 < n) :
    Spec.chunks xs.flatten n = xs := by
  rw [chunks_eq _ n xs.length h.length.symm hn]
  have hc : (xs.flatten.length + n - 1) / n = xs.length := by
    rw [h.length, show n * xs.length + n - 1 = n * xs.length + (n-1) by omega,
      Nat.mul_add_div hn, Nat.div_eq_of_lt (by omega), Nat.add_zero]
  have fields := LeanCrypto.chunks_flatten xs n hn h
  rw [LeanCrypto.chunks, hc] at fields
  exact fields

theorem th_length (p a x : Bytes) : (run (Spec.th p a x)).length = 20 := by
  rw [run_th, th, List.length_take, keccak_length]
  rfl

theorem shake_length (xs : Bytes) (n : Nat) : (run (Spec.shake256 xs n)).length = n := by
  rw [Spec.shake256, run_map, Vector.length_toList]

theorem secrets_shape (p s : Bytes) (k : Nat) (a : Bytes) :
    let xs := run (Spec.secrets p s k a)
    xs.length = k ∧ Fixed 20 xs := by
  rw [Spec.secrets, run_map, chunks_eq _ Spec.N k (by rw [shake_length, Nat.mul_comm]) (by decide)]
  constructor
  · simp [chunks]
  · intro b hb
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
    have := List.mem_range.mp hi
    rw [List.length_take, List.length_drop, shake_length]
    unfold Spec.N
    omega

theorem read_at {α : Type} (xs : List α) (i : Nat) (d : α) (h : i < xs.length) :
    xs.getD i d = xs[i] := by simp [List.getD_eq_getElem?_getD, h]

theorem Fixed.get {xs : List Bytes} {n : Nat} (h : Fixed n xs) (i : Nat) (hi : i < xs.length) :
    (xs.getD i []).length = n := by
  rw [read_at _ _ _ hi]
  exact h _ (List.getElem_mem _)

abbrev Parent := Nat → Nat → Bytes → Spec.Perm Bytes

def path (rows : List (List Bytes)) (i height : Nat) :=
  (List.range height).map fun z => (rows.getD z []).getD ((i / 2^z) ^^^ 1) []

section
variable (f : Parent) (leaves : List Bytes)

private def row : Nat → List Bytes
  | 0 => leaves
  | z+1 =>
    let low := row z
    (List.range (low.length / 2)).map fun j =>
      run (f (z+1) j (low.getD (2*j) [] ++ low.getD (2*j+1) []))

private theorem row_len (z : Nat) : (row f leaves z).length = leaves.length / 2^z := by
  induction z with
  | zero => simp [row]
  | succ z ih => simp [row, ih, Nat.div_div_eq_div_mul, Nat.pow_succ]

private theorem rows_eq (h : Nat) :
    run (Spec.merkle f h leaves) = (List.range (h+1)).map (row f leaves) := by
  induction h with
  | zero => rw [Spec.merkle, run_pure]; rfl
  | succ h ih =>
    have last : ((List.range (h+1)).map (row f leaves)).getLastD [] = row f leaves h := by
      rw [List.range_succ, List.map_append]
      exact List.getLastD_concat
    rw [Spec.merkle, run_bind, ih]
    simp only [last, run_bind, run_mapM, run_pure]
    rw [List.range_succ (n := h+1), List.map_append]
    rfl

private theorem get_row (h z : Nat) (hz : z ≤ h) :
    (run (Spec.merkle f h leaves)).getD z [] = row f leaves z := by
  rw [rows_eq, read_at _ _ _ (by simp; omega), List.getElem_map, List.getElem_range]

private theorem row_fixed (hu : Fixed 20 leaves)
    (hf : ∀ a b x, (run (f a b x)).length = 20) (z : Nat) :
    Fixed 20 (row f leaves z) := by
  cases z with
  | zero => exact hu
  | succ z =>
    intro x hx
    rw [row] at hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    exact hf _ _ _

private theorem row_node (z i : Nat) (hi : i < (row f leaves z).length) :
    (row f leaves z).getD i [] = LeanCrypto.Merkle.node
      (fun j => leaves.getD j []) (· ++ ·) (fun a b x => run (f a b x)) z i := by
  induction z generalizing i with
  | zero => rfl
  | succ z ih =>
    rw [row] at hi ⊢
    rw [read_at _ _ _ hi, List.getElem_map, List.getElem_range, LeanCrypto.Merkle.node]
    simp only [List.length_map, List.length_range] at hi
    rw [ih (2*i) (by omega), ih (2*i+1) (by omega)]

theorem climb_path (i h : Nat) (hi : i < 2^h) (hl : leaves.length = 2^h)
    (hu : Fixed 20 leaves) (hf : ∀ a b x, (run (f a b x)).length = 20) :
    let rows := run (Spec.merkle f h leaves)
    Fixed 20 (path rows i h) ∧
      run (Spec.climb f (leaves.getD i []) i (path rows i h)) = (rows.getD h []).getD 0 [] := by
  have bound (z : Nat) (hz : z < h) :
      LeanCrypto.Merkle.siblingIndex i z < (row f leaves z).length := by
    rw [row_len, hl, ← Nat.pow_sub_mul_pow 2 hz.le, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact LeanCrypto.Merkle.sibling_in_range h z i hz hi
  constructor
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hz
    rw [get_row f leaves h z lt.le]
    exact (row_fixed f leaves hu hf z).get _ (bound z lt)
  · let leaf := fun j => leaves.getD j []
    let parent := fun a b x => run (f a b x)
    have siblings : path (run (Spec.merkle f h leaves)) i h =
        (List.range h).map (fun z =>
          LeanCrypto.Merkle.node leaf (· ++ ·) parent z (LeanCrypto.Merkle.siblingIndex i z)) := by
      apply List.map_congr_left
      intro z hz
      have lt := List.mem_range.mp hz
      rw [get_row f leaves h z lt.le]
      exact row_node f leaves z _ (bound z lt)
    rw [run_climb, siblings, get_row f leaves h h le_rfl, row_node _ _ _ _
      (by rw [row_len, hl, Nat.div_self (Nat.two_pow_pos _)]; decide)]
    have hc := LeanCrypto.Merkle.climb_path leaf (· ++ ·) parent i h
    rw [Nat.div_eq_of_lt hi] at hc
    rw [climb, List.foldl_eq_foldlM]
    exact hc

end
end V160

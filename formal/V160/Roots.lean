module
public import V160.Verify
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.chain
  Spec.randomizer Spec.forsSign Spec.position Spec.secrets Spec.wotsCounter Spec.wotsSign
  Spec.wotsPkFromSig Spec.signLayer Spec.verifyLayer Spec.ATTEMPTS
set_option maxHeartbeats 500000

def Fixed (n : Nat) (xs : List Bytes) := ∀ x ∈ xs, x.length = n

theorem Fixed.length {xs : List Bytes} {n : Nat} (h : Fixed n xs) :
    xs.flatten.length = n * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    simp only [Fixed, List.forall_mem_cons] at h
    rw [List.flatten_cons, List.length_append, h.1, ih h.2, List.length_cons,
      Nat.mul_succ, Nat.add_comm]

theorem take_field {a : Bytes} {n : Nat} (h : a.length = n) (b : Bytes) :
    (a ++ b).take n = a := h ▸ List.take_left

theorem drop_field {a : Bytes} {n : Nat} (h : a.length = n) (b : Bytes) :
    (a ++ b).drop n = b := h ▸ List.drop_left

theorem Fixed.decode {xs : List Bytes} {n : Nat} (h : Fixed n xs) (hn : 0 < n) :
    Spec.chunks xs.flatten n = xs := by
  rw [chunks_eq _ n xs.length h.length.symm hn]
  induction xs with
  | nil => simp [chunks]
  | cons x xs ih =>
    simp only [Fixed, List.forall_mem_cons] at h
    rw [List.length_cons, chunks_succ, List.flatten_cons, take_field h.1, drop_field h.1, ih h.2]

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

private theorem climb_row (i h : Nat) (hi : i < leaves.length) (hl : leaves.length = 2^h)
    (z : Nat) (hz : z ≤ h) :
    run (Spec.climb f (leaves.getD i []) i (path (run (Spec.merkle f h leaves)) i z)) =
      (row f leaves z).getD (i / 2^z) [] := by
  induction z with
  | zero => simp [Spec.climb, path, run_pure, row]
  | succ z ih =>
    have hp : i / 2^(z+1) = i / 2^z / 2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hj : i / 2^z / 2 < (row f leaves z).length / 2 := by
      rw [row_len, ← hp, Nat.div_div_eq_div_mul, ← Nat.pow_succ, hl,
          ← Nat.pow_sub_mul_pow 2 hz, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
      apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← Nat.pow_add, Nat.sub_add_cancel hz]
      omega
    specialize ih (by omega)
    rw [run_climb, climb, path] at ih ⊢
    rw [List.range_succ, List.map_append, List.zipIdx_append, List.foldl_append, ih]
    simp only [List.length_map, List.length_range, Nat.zero_add, List.map_cons, List.map_nil,
      List.zipIdx_cons, List.zipIdx_nil, List.foldl_cons, List.foldl_nil, hp, get_row f leaves h z (by omega)]
    conv => rhs; rw [row, read_at _ _ _ (by simpa using hj), List.getElem_map, List.getElem_range]
    generalize i / 2^z = j
    have hd : (j ^^^ 1) / 2 = j / 2 := by simp [Nat.xor_div_two]
    have hm : (j ^^^ 1) % 2 = 1 ↔ j % 2 ≠ 1 := by simp
    split
    · rw [show j ^^^ 1 = 2*(j/2)+1 by omega, show 2*(j/2) = j by omega]
    · rw [show j ^^^ 1 = 2*(j/2) by omega, show 2*(j/2)+1 = j by omega]

theorem climb_path (i h : Nat) (hi : i < 2^h) (hl : leaves.length = 2^h)
    (hu : Fixed 20 leaves) (hf : ∀ a b x, (run (f a b x)).length = 20) :
    let rows := run (Spec.merkle f h leaves)
    Fixed 20 (path rows i h) ∧
      run (Spec.climb f (leaves.getD i []) i (path rows i h)) = (rows.getD h []).getD 0 [] := by
  constructor
  · intro x hx
    obtain ⟨z, hz, rfl⟩ := List.mem_map.mp hx
    have lt := List.mem_range.mp hz
    rw [get_row f leaves h z lt.le]
    apply (row_fixed f leaves hu hf z).get
    rw [row_len, hl, ← Nat.pow_sub_mul_pow 2 lt.le, Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    apply Nat.xor_lt_two_pow
    · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).mpr
      rw [← Nat.pow_add, Nat.sub_add_cancel lt.le]
      exact hi
    · have := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ h-z by omega)
      omega
  · rw [climb_row f leaves i h (by omega) hl h le_rfl, get_row f leaves h h le_rfl, Nat.div_eq_of_lt hi]

end
end V160

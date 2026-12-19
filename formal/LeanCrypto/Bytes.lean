module

@[expose] public section
namespace LeanCrypto

abbrev Bytes := List UInt8
abbrev Field (n : Nat) := Vector UInt8 n

/-- Parse exactly one fixed-width field. Trailing bytes are an error. -/
def parse (n : Nat) (xs : Bytes) : Option (Field n) :=
  if h : xs.length = n then some ⟨xs.toArray, by simp [h]⟩ else none

theorem parse_exact {n : Nat} (xs : Field n) : parse n xs.toList = some xs := by
  obtain ⟨a, ha⟩ := xs
  simp [parse, ha]

theorem parse_iff {n : Nat} {xs : Bytes} {v : Field n} :
    parse n xs = some v ↔ xs = v.toList := by
  constructor
  · unfold parse
    split
    · next h =>
      subst n
      rintro ⟨⟩
      simp [Vector.toList]
    · simp
  · rintro rfl
    exact parse_exact v

theorem parse_wrong_length {n : Nat} {xs : Bytes} (h : xs.length ≠ n) :
    parse n xs = none := by simp [parse, h]

/-- The final chunk may be short. The inverse requires nonempty, uniform fields. -/
def chunks (xs : Bytes) (size : Nat) : List Bytes :=
  (List.range ((xs.length + size - 1) / size)).map fun i => (xs.drop (size * i)).take size

theorem fields_length (fields : List Bytes) (size : Nat) (hw : ∀ x ∈ fields, x.length = size) :
    fields.flatten.length = size * fields.length := by
  induction fields with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [hw x (by simp),ih (by intro y hy; exact hw y (by simp [hy])),Nat.add_comm]

/-- Fixed-size signature fields survive concatenation and chunk decoding. -/
theorem chunks_flatten (fields : List Bytes) (size : Nat) (hs : 0 < size)
    (hw : ∀ x ∈ fields, x.length = size) : chunks fields.flatten size = fields := by
  have hlen := fields_length fields size hw
  have hc : (fields.flatten.length + size - 1)/size = fields.length := by
    rw [hlen,show size * fields.length + size - 1 = size * fields.length + (size-1) by omega,
      Nat.mul_add_div hs,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  unfold chunks
  rw [hc]
  clear hc hlen
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_map,List.getElem_range]
    induction fields generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      have hx := hw x (List.mem_cons_self ..)
      cases i with
      | zero => simp [hx]
      | succ i =>
        simp only [List.flatten_cons,List.drop_append,Nat.mul_succ,hx,Nat.add_sub_cancel_right,
          List.drop_eq_nil_iff.mpr (show x.length ≤ size*i+size by omega),List.nil_append,List.getElem_cons_succ]
        apply ih (by intro y hy; exact hw y (List.mem_cons_of_mem _ hy)) i
        simpa using hi

end LeanCrypto

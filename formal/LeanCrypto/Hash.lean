module

public import LeanCrypto.Bytes

@[expose] public section
namespace LeanCrypto

/-- Only the output width is assumed. -/
structure Hash (width : Nat) where
  digest : Bytes → Bytes
  length : ∀ input, (digest input).length = width

theorem Hash.truncate_length {n width : Nat} (hash : Hash width) (input : Bytes) (h : n ≤ width) :
    ((hash.digest input).take n).length = n := by
  rw [List.length_take, hash.length, Nat.min_eq_left h]

namespace Xof

structure Reader where
  input : Bytes
  offset : Nat := 0

def update (input chunk : Bytes) : Bytes := input ++ chunk

def finalize (input : Bytes) : Reader := ⟨input, 0⟩

variable (output : Bytes → Nat → Bytes)

def read (r : Reader) (n : Nat) : Bytes × Reader :=
  ((output r.input (r.offset + n)).drop r.offset, { r with offset := r.offset + n })

theorem read_length (length : ∀ input n, (output input n).length = n) (r : Reader) (n : Nat) :
    (read output r n).1.length = n := by
  simp [read, length]

theorem read_cursor (r : Reader) (n : Nat) :
    (read output r n).2 = ⟨r.input, r.offset + n⟩ := rfl

theorem read_eq_slice
    (stable : ∀ {m n : Nat}, m ≤ n → ∀ input, (output input n).take m = output input m)
    (r : Reader) (n total : Nat) (h : r.offset + n ≤ total) :
    (read output r n).1 = ((output r.input total).drop r.offset).take n := by
  rw [List.take_drop, stable h]
  rfl

end Xof
end LeanCrypto

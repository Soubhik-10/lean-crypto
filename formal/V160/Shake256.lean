module
public import Scheme.Shake
public import Spec.Keccak
@[expose] public section

/- The 144-bit reader imports Statement.LeanSphincs, which defines a different
   Sphincs namespace. Use the pinned 160-v1 sponge for this build. -/
namespace Implementation.Shake256

structure Reader where
  input : List UInt8
  offset : Nat

def update (input chunk : List UInt8) := input ++ chunk

def finalize (input : List UInt8) : Reader := ⟨input, 0⟩

variable (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)

def read (r : Reader) (n : Nat) : List UInt8 × Reader :=
  let bytes := leanSphincs.Keccak.shake256With π r.input (r.offset + n)
  (bytes.run.toList.drop r.offset, { r with offset := r.offset + n })

theorem read_length (r : Reader) (n : Nat) : (read π r n).1.length = n := by
  simp [read]

end Implementation.Shake256

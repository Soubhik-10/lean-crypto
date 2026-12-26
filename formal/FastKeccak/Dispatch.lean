module
public import FastKeccak.Contracts

@[expose] public section
namespace FastKeccak
open EthLib.Cryptography.Hash

structure Features where
  avx2 : Bool
  avx512f : Bool
  avx512vl : Bool

def Features.native (target : Features) :=
  target.avx2 && target.avx512f && target.avx512vl

/-- cpufeatures returns true without a runtime probe if all flags are enabled. -/
def Features.get (target : Features) (probe : Bool) := target.native || probe

/-- The OS must also preserve the required YMM, mask and ZMM state. -/
def Ready (cpu : Features) (os : Bool) : Prop :=
  cpu.avx2 ∧ cpu.avx512f ∧ cpu.avx512vl ∧ os

/-- External deployment assumptions for the compile-time feature flags. -/
structure ValidTarget (target cpu : Features) (os : Bool) : Prop where
  avx2 : target.avx2 → cpu.avx2
  avx512f : target.avx512f → cpu.avx512f
  avx512vl : target.avx512vl → cpu.avx512vl
  state : target.native → os

/-- Both unsafe calls require all three features and OS support. Runtime
    detection (including cached results) is assumed sound on the executing CPU. -/
theorem accelerated_safe (target cpu : Features) (os probe : Bool)
    (valid : ValidTarget target cpu os) (sound : probe → Ready cpu os)
    (standalone : Bool) (n : Nat)
    (used : selected standalone n target.native (target.get probe)) : Ready cpu os := by
  have get : target.native = true ∨ probe = true := by
    simpa [Features.get] using (Bool.and_eq_true_iff.mp used).2
  rcases get with native | detected
  · have state := valid.state native
    simp [Features.native, and_assoc] at native
    exact ⟨valid.avx2 native.1, valid.avx512f native.2.1, valid.avx512vl native.2.2, state⟩
  · exact sound detected

/-- The signing helper's compile-time WIDTH in fast_batch.rs. -/
def helperWidth (target : Features) (n : Nat) :=
  if n == Rust.nodeSize && !target.native then 4 else width target.avx2

theorem native_exception (target : Features) (probe : Bool) (native : target.native) :
    selected false 20 target.native (target.get probe) = false ∧
    selected true 20 target.native (target.get probe) = true ∧
    width target.avx2 = 4 ∧ helperWidth target 20 = 4 := by
  have avx2 : target.avx2 = true := by
    simp [Features.native, and_assoc] at native
    exact native.1
  simp [selected, Features.get, native, helperWidth, width, avx2, widths.1]

/-- Both callers have four slots for 20-byte nodes. Portable code consumes
    exactly one group of four or two consecutive groups of two. -/
theorem fallback_layout (target : Features) :
    helperWidth target 20 = Rust.outerWidth ∧ Rust.outerWidth = 4 ∧
    Rust.outerWidth / width target.avx2 * width target.avx2 = Rust.outerWidth ∧
    Rust.outerWidth / width target.avx2 = (if target.avx2 then 1 else 2) := by
  rcases target with ⟨a, f, vl⟩
  cases a <;> cases f <;> cases vl <;> decide

theorem call_contracts (target cpu : Features) (os probe : Bool)
    (valid : ValidTarget target cpu os) (sound : probe → Ready cpu os)
    (messages : Fin 4 → ByteArray) (j : Fin 4) (h : (messages j).size < Rust.rate) :
    (∀ standalone : Bool, selected standalone 20 target.native (target.get probe) → Ready cpu os) ∧
    dispatch true target.avx2 target.native (target.get probe) messages j =
      Keccak.keccak256 (messages j) ∧
    (dispatch false target.avx2 target.native (target.get probe) messages j).toList.take 20 =
      (Keccak.keccak256 (messages j)).toList.take 20 := by
  exact ⟨fun st => accelerated_safe _ _ _ _ valid sound st 20,
    dispatch_correct _ _ _ _ _ _ h, node_prefix _ _ _ _ _ h⟩

end FastKeccak

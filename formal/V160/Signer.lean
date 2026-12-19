module
public import LeanSphincs.Contracts
open Aeneas.Std lean_sphincs.v160
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.signLayer
  Spec.randomizer Spec.forsSign Spec.position Spec.secrets

/-- The upstream signer erases the point of failure. Preserve that information
    at the four search sites for comparison with the two Rust error variants. -/
def signDetailed (sk : Spec.SecretKey) (m : Message) : Except signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ msg)
  let some (r, index, indices) := run (Spec.randomizer sk msg Spec.ATTEMPTS (Spec.toNat (o.take Spec.N)))
    | throw .RandomizerExhausted
  let (tree, leaf) := Spec.position index 0
  let (node, fors) := run (Spec.forsSign sk.P sk.S tree leaf indices)
  let some (a, node) := run (Spec.signLayer sk index 0 node) | throw (.CounterExhausted 0#u8)
  let some (b, node) := run (Spec.signLayer sk index 1 node) | throw (.CounterExhausted 1#u8)
  let some (c, _) := run (Spec.signLayer sk index 2 node) | throw (.CounterExhausted 2#u8)
  return r ++ fors ++ a ++ b ++ c

theorem sign_erasure (sk : Spec.SecretKey) (m : Message) :
    (signDetailed sk m).toOption = run (Spec.sign sk m.bytes.toList) := by
  unfold signDetailed
  rw [Spec.sign, ite_eq_right (by simp [Spec.MSG_LEN]), run_bind, run_hash, run_bind]
  dsimp only
  cases run (Spec.randomizer sk _ _ _) with
  | none => exact (run_pure _).symm
  | some found =>
    rcases found with ⟨r, index, indices⟩
    simp only [run_bind]
    rcases run (Spec.signLayer sk index 0 _) with _ | ⟨a, n⟩
    · exact (run_pure _).symm
    simp only [run_bind]
    rcases run (Spec.signLayer sk index 1 n) with _ | ⟨b, n'⟩
    · exact (run_pure _).symm
    simp only [run_bind]
    cases run (Spec.signLayer sk index 2 n') <;> simp only [run_pure] <;> rfl

end V160

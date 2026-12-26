module
public import LeanSphincs.Contracts
open Aeneas.Std lean_sphincs.v160
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.signLayer
  Spec.randomizer Spec.forsSign Spec.position Spec.secrets

def Source.signedBytes (out : core.result.Result (Source.Block 6772#usize) signing.SignError) :
    Except signing.SignError Bytes :=
  match out with
  | .Ok sig => .ok (Source.native sig.val)
  | .Err e => .error e

def remaining (sk : Spec.SecretKey) (index : Nat) : Nat → Nat → Bytes → Bytes →
    Except signing.SignError Bytes
  | _, 0, _, prior => .ok prior
  | j, fuel + 1, node, prior =>
    match run (Spec.signLayer sk index j node) with
    | none => .error (.CounterExhausted ⟨BitVec.ofNat 8 j⟩)
    | some (sig, root) => remaining sk index (j + 1) fuel root (prior ++ sig)

def signLayers (sk : Spec.SecretKey) (index : Nat) (node prior : Bytes) :=
  remaining sk index 0 3 node prior

/-- The upstream signer erases the point of failure. Preserve that information
    at the four search sites for comparison with the two Rust error variants. -/
def signDetailed (sk : Spec.SecretKey) (m : Message) : Except signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ msg)
  let some (r, index, indices) := run (Spec.randomizer sk msg Spec.ATTEMPTS (Spec.toNat (o.take Spec.N)))
    | throw .RandomizerExhausted
  let (tree, leaf) := Spec.position index 0
  let (node, fors) := run (Spec.forsSign sk.P sk.S tree leaf indices)
  signLayers sk index node (r ++ fors)

theorem sign_erasure (sk : Spec.SecretKey) (m : Message) :
    (signDetailed sk m).toOption = run (Spec.sign sk m.bytes.toList) := by
  simp only [signDetailed,signLayers,remaining]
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

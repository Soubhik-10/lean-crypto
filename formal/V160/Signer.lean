module
public import LeanSphincs.Contracts
open Aeneas.Std lean_sphincs.v160
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.signLayer
  Spec.randomizer Spec.forsSign Spec.position Spec.secrets

theorem shake_length (xs : Bytes) (n : Nat) : (run (Spec.shake256 xs n)).length = n := by
  rw [Spec.shake256, run_map, Vector.length_toList]

private theorem top_root_length (p : Bytes) (nodes : List Bytes) (h : nodes.length = 10)
    (initial : Bytes) :
    (nodes.zipIdx.foldl (fun v pair =>
      run (Spec.treeNode p 2 0 (10 + pair.2 + 1) 0 (v ++ pair.1))) initial).length = 20 := by
  have hn : nodes.zipIdx ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [h] at this
  generalize nodes.zipIdx = path at hn ⊢
  induction path using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs b _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil, Spec.treeNode, run_th, th,
      List.length_take, keccak_length]
    rfl

/-- The standard-profile reference builds a 40-byte public key with the
    20-byte public seed first, including for the pruned top tree. -/
theorem keygen_fields (seed : Vector UInt8 32) :
    let (pk, sk) := run (Spec.keygen seed.toList Spec.Profile.standard.b)
    pk = sk.P ++ sk.root ∧ pk.length = 40 ∧ sk.P.length = 20 ∧ sk.root.length = 20 ∧
      sk.prf.length = 32 ∧ sk.b = 10 ∧ sk.surrogates.length = 10 ∧ sk.S = seed.toList := by
  have hsur (p : Bytes) : (run (Spec.secrets p seed.toList 10 (Spec.adrs 2 0 Spec.SURROGATE))).length = 10 := by
    rw [Spec.secrets, run_map, chunks_eq _ Spec.N 10 (by rw [shake_length]; rfl) (by decide)]
    simp [chunks]
  rw [Spec.keygen]
  simp only [show Spec.Profile.standard.b = 10 from rfl, show 20 - 10 = 10 from rfl,
    ite_eq_left (by decide : 10 < 20), run_bind, run_pure, run_foldlM, hsur,
    top_root_length _ _ (hsur _), List.length_append, List.length_take, List.length_drop, shake_length]
  repeat' constructor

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

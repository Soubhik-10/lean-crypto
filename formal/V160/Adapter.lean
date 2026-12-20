module
public import V160.Roundtrip
public import Adapters.V160

@[expose] public section
namespace V160
open leanSphincs HashSig Sphincs
attribute [local irreducible] run keccak layerRoot messageDigest forsKey Spec.sign Spec.keygen

/-- Supply the shared adapter with leanVM's three-layer recovery computation. -/
def recover (key : Adapters.V160.PublicKey) (msg : Adapters.V160.Message) (raw : Bytes) :
    Option (LeanCrypto.Field 20) := do
  let bytes ← LeanCrypto.parse 6772 raw
  let sig : Signature := ⟨bytes⟩
  let pk : PublicKey := ⟨key⟩
  let (index, indices) := messageDigest sig.randomizer pk.seed pk.root ⟨msg⟩
  let (tree, leaf) := position index 0
  let signed := forsKey pk.seed tree leaf indices sig.forsOpenings
  let root ← (List.range layerHeights.length).foldlM
    (fun v layer => layerRoot pk.seed index layer v (sig.layer layer)) signed
  LeanCrypto.parse 20 root

private theorem root_match (key : Adapters.V160.PublicKey) (r : Option Bytes) :
    Adapters.V160.matchesRoot key (r.bind (LeanCrypto.parse 20)) =
      (r == some (key.toList.drop 20)) := by
  cases r with
  | none => rfl
  | some x =>
    simp only [Adapters.V160.matchesRoot, Option.bind_some, LeanCrypto.parse]
    split
    · simp
    · rename_i hx
      have ne : x ≠ key.toList.drop 20 := by
        intro e
        rw [e] at hx
        simp at hx
      simp [ne]

theorem adapter_verify (key : Adapters.V160.PublicKey) (msg : Adapters.V160.Message) (raw : Bytes) :
    Adapters.V160.verify recover key msg raw =
      run (Spec.verify key.toList msg.toList raw) := by
  by_cases h : raw.length = 6772
  · let b : LeanCrypto.Field 6772 := ⟨raw.toArray, by simp [h]⟩
    have e : raw = b.toList := by simp [b]
    rw [e]
    refine Eq.trans ?_ (verify_typed ⟨key⟩ ⟨msg⟩ ⟨b⟩).symm
    simp only [Adapters.V160.verify, Vector.length_toList, beq_self_eq_true, Bool.true_and,
      recover, LeanCrypto.parse_exact, verify]
    exact root_match key _
  · rw [verify_slices]
    have bad : (raw.length == 6772) = false := beq_eq_false_iff_ne.mpr h
    rw [Adapters.V160.verify, bad, Bool.false_and, verifyBytes, dite_eq_right (fun he => h he.2.2)]

/-- The shared adapter uses exactly the reference digest framing, including the message suffix. -/
theorem adapter_input (r : LeanCrypto.Field 20) (key : Adapters.V160.PublicKey)
    (msg : Adapters.V160.Message) :
    r.toList ++ key.toList ++ LeanCrypto.frame Adapters.V160.context msg.toList =
      messageDigestInput r.toList (PublicKey.seed ⟨key⟩) (PublicKey.root ⟨key⟩) ⟨msg⟩ := by
  rw [(message_roundtrip _ ⟨key⟩ ⟨msg⟩ (by simp)).1,
    (Adapters.V160.digest_input r key msg).1]
  have he : [0,18] ++ Adapters.V160.context = Spec.FRAME := by decide +kernel
  rw [List.append_assoc _ [0,18], he]

end V160

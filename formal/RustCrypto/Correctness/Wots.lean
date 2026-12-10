module
public import Implementation.Algorithms
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs Sphincs.Verification Sphincs.KeyGenerationAndSigning
open HashSig (WinternitzDigit ChainStep)

/-- Completing a chain opened at its signed digit reaches the public endpoint. -/
theorem chain_append (f : ChainStep → Digest → Id Digest) (digit : WinternitzDigit) (x : Digest) :
    walkChain f digit.val (3-digit.val) (walkChain f 0 digit.val x) = walkChain f 0 3 x := by
  rcases digit with ⟨d,hd⟩
  have h : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by change d < 4 at hd; omega
  rcases h with rfl | rfl | rfl | rfl <;> rfl

/-- Every successful bounded search produces an opening of the public WOTS leaf. -/
theorem otsLeaf_findCounter (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (msg : Digest)
    (fuel start : Nat) (counter : EncodingCounter) (values : ChainIndex → Digest)
    (h : otsSignFrom (m := Id) π key layer tree leaf msg fuel start = some (counter,values)) :
    otsLeaf (m := Id) π key.publicSeed layer tree leaf msg counter values =
      some (otsPublicLeaf (m := Id) π key layer tree leaf) := by
  rw [← Implementation.search_eq_otsSignFrom] at h
  cases hs : Implementation.search (fun n => encode (m := Id) π key.publicSeed layer tree leaf msg
      (BitVec.ofNat counterBits n)) fuel start with
  | none => rw [hs] at h; contradiction
  | some pair =>
    rcases pair with ⟨n,digits⟩
    have hc := (Implementation.search_some_spec _ _ _ _ _ hs).2.2.1
    simp only [hs, Option.map_some, Implementation.sequenceFin_id] at h
    rcases h with ⟨rfl,rfl⟩
    simp only [otsLeaf, otsPublicLeaf, Bind.bind, Pure.pure, hc, Implementation.sequenceFin_id]
    apply congrArg some
    apply congrArg (leafHash (m := Id) π key.publicSeed layer tree leaf)
    funext i
    exact chain_append _ (digits i) _
end RustCrypto.CanonicalCorrectness

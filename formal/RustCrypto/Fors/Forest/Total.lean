module
public import RustCrypto.Fors.Forest.Short
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem recover_trees_short_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : reader.val.length < 5544)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees address reader (ForsDigest.digestBytes digest) roots ⦃ out =>
      out.1 = none ∧ out.2.1 = address ∧ out.2.2.1.val = reader.val.drop (396*(reader.val.length/396)) ⦄ := by
  unfold lean_sphincs.fors.recover_trees
  step with clone_array_spec address as ⟨addresses,haddresses⟩
  have hframes : ∀ j : Fin width, ForsBatch.forsFrame (addresses[j.val]!) seed idx := by
    intro j
    rw [haddresses j.val j.isLt]
    exact hframe
  step with short_loop_spec reader roots addresses digest seed idx hreader hframes
    as ⟨status,remaining,nextRoots,hstatus,hremaining⟩
  exact ⟨hstatus,hremaining⟩

/-- The verifier rejects every truncated forest, consuming exactly its complete batches. -/
@[step] theorem recover_fors_short_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : reader.val.length < 5544) (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1 = none ∧ instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop (396*(reader.val.length/396)) ⦄ := by
  apply recover_fors_of_short_trees address reader digest seed idx (396*(reader.val.length/396)) hframe
  intro a roots h
  apply WP.spec_mono (recover_trees_short_spec a reader roots digest seed idx hreader h)
  rintro out ⟨ho,hkeep,hr⟩
  exact ⟨ho,hkeep ▸ h,hr⟩

/-- The production verifier's result and remaining bytes for every input length. -/
@[step] theorem recover_fors_total_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1.map nativeNode =
        (if 5544 ≤ reader.val.length then some (canonicalRecover reader.val digest seed idx) else none) ∧
      instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop (if 5544 ≤ reader.val.length then 5544 else 396*(reader.val.length/396)) ⦄ := by
  by_cases hroom : 5544 ≤ reader.val.length
  · simpa only [ite_eq_left hroom] using recover_fors_statement_spec address reader digest seed idx hroom hframe
  · apply WP.spec_mono (recover_fors_short_spec address reader digest seed idx (by omega) hframe)
    rintro out ⟨hstatus,hnext,hremaining⟩
    simp only [ite_eq_right hroom,hstatus,Option.map_none]
    exact ⟨True.intro,hnext,hremaining⟩


end RustCrypto.ForsForest

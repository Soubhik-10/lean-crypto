module
public import RustCrypto.Fors.Scalar.ShortLoop
public import RustCrypto.Fors.Scalar.Full
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.ForsForest
open RustCrypto.ForsForest RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.WotsEthlib RustCrypto.ForsForest
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem recover_trees_short_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : reader.val.length < 5544)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees address reader (ForsDigest.digestBytes digest) roots ⦃ out =>
      out.1 = none ∧ ForsBatch.forsFrame out.2.1 seed idx ∧
      out.2.2.1.val = reader.val.drop (18*(reader.val.length/18)) ⦄ := by
  unfold lean_sphincs.fors.recover_trees
  step with short_loop_spec address reader roots digest seed idx hreader hframe
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnextFrame,hremaining⟩
  exact ⟨hstatus,hnextFrame,hremaining⟩

/-- The verifier rejects every truncated forest, consuming exactly its complete batches. -/
@[step] theorem recover_fors_short_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : reader.val.length < 5544) (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1 = none ∧ instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop (18*(reader.val.length/18)) ⦄ := by
  apply recover_fors_of_short_trees address reader digest seed idx (18*(reader.val.length/18)) hframe
  intro a roots h
  exact recover_trees_short_spec a reader roots digest seed idx hreader h

/-- The production verifier's result and remaining bytes for every input length. -/
@[step] theorem recover_fors_total_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1.map nativeNode =
        (if 5544 ≤ reader.val.length then some (canonicalRecover reader.val digest seed idx) else none) ∧
      instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop (if 5544 ≤ reader.val.length then 5544 else 18*(reader.val.length/18)) ⦄ := by
  by_cases hroom : 5544 ≤ reader.val.length
  · simpa only [ite_eq_left hroom] using recover_fors_statement_spec address reader digest seed idx hroom hframe
  · apply WP.spec_mono (recover_fors_short_spec address reader digest seed idx (by omega) hframe)
    rintro out ⟨hstatus,hnext,hremaining⟩
    simp only [ite_eq_right hroom,hstatus,Option.map_none]
    exact ⟨True.intro,hnext,hremaining⟩


end RustCrypto.ForsScalar

module
public import RustCrypto.Fors.Scalar.Loop
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.ForsForest RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem recover_trees_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : 5544 ≤ reader.val.length)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees address reader (ForsDigest.digestBytes digest) roots ⦃ out =>
      out.1 = some () ∧ ForsBatch.forsFrame out.2.1 seed idx ∧
      out.2.2.1.val = reader.val.drop 5544 ∧
      nativeBytes out.2.2.2 = nativeBytes roots ++ rootsBefore reader.val digest seed idx 28 ⦄ := by
  unfold lean_sphincs.fors.recover_trees
  step with loop_spec address reader roots digest seed idx hreader hframe
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnextFrame,hremaining,hroots⟩
  exact ⟨hstatus,hnextFrame,hremaining,hroots⟩

/-- The translated verifier consumes 5,544 FORS bytes and compresses 28 release roots in order. -/
@[step] theorem recover_fors_statement_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : 5544 ≤ reader.val.length) (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1.map nativeNode = some (canonicalRecover reader.val digest seed idx) ∧
      instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 5544 ⦄ := by
  apply recover_fors_of_trees address reader digest seed idx hframe
  intro a roots h
  exact recover_trees_spec a reader roots digest seed idx hreader h

end RustCrypto.ForsScalar

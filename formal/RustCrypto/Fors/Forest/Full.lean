module
public import RustCrypto.Fors.Forest.Loop
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem recover_trees_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat)
    (hreader : 3168 ≤ reader.val.length)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees address reader digest roots ⦃ out =>
      out.1 = some () ∧ out.2.1 = address ∧ out.2.2.1.val = reader.val.drop 3168 ∧
      nativeBytes out.2.2.2 = nativeBytes roots ++ rootsBefore reader.val digest seed idx 16 ⦄ := by
  unfold lean_sphincs.fors.recover_trees
  step with clone_array_spec address as ⟨addresses,haddresses⟩
  have hframes : ∀ j : Fin width, ForsBatch.forsFrame (addresses[j.val]!) seed idx := by
    intro j
    rw [haddresses j.val j.isLt]
    exact hframe
  step with forest_loop_spec reader roots addresses digest seed idx hreader hframes
    as ⟨status,remaining,nextRoots,hstatus,hremaining,hroots⟩
  exact ⟨hstatus,hremaining,hroots⟩

/-- The translated verifier consumes 3,168 FORS bytes and compresses 16 release roots in order. -/
@[step] theorem recover_fors_statement_spec (address : Address) (reader : Slice U8)
    (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat)
    (hreader : 3168 ≤ reader.val.length) (hframe : instanceFrame address seed idx) :
    lean_sphincs.fors.recover_fors address reader digest
      (stepWord (Sphincs.position idx 0).2) ⦃ out =>
      out.1.map nativeNode = some (canonicalRecover reader.val digest seed idx) ∧
      instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 3168 ⦄ := by
  apply recover_fors_of_trees address reader digest seed idx hreader hframe
  intro a roots h
  apply WP.spec_mono (recover_trees_spec a reader roots digest seed idx hreader h)
  rintro out ⟨ho,hkeep,htail⟩
  exact ⟨ho,hkeep ▸ h,htail⟩

end RustCrypto.ForsForest

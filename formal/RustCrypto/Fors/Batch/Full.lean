module
public import RustCrypto.Fors.Batch.Bridge
public import RustCrypto.Fors.Batch.Source
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain RustCrypto.TweakableBridge

/-- The two production lanes recover their release FORS trees, including all ten siblings. -/
@[step] theorem recover_batch_statement_spec (addresses : Aeneas.Std.Array Address 2#usize)
    (openings : Aeneas.Std.Array (Aeneas.Std.Array U8 198#usize) 2#usize)
    (positions : Aeneas.Std.Array U32 2#usize) (seed : Node) (idx : Sphincs.Index)
    (trees : Fin 2 → Sphincs.ForsTreeIndex) (leaves : Fin 2 → Sphincs.ForsLeafIndex)
    (hpositions : ∀ j : Fin 2, (positions[j.val]!).val = (trees j).val * 1024 + (leaves j).val)
    (hframes : ∀ j : Fin 2, forsFrame (addresses[j.val]!) seed idx) :
    lean_sphincs.fors.recover_batch addresses openings positions ⦃ out =>
      ∀ j : Fin 2, nativeNode (out.1[j.val]!) =
        Sphincs.Verification.forsTreeRecover (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
          idx (trees j) (leaves j) (nativeOpening (openings[j.val]!)) ∧
        forsFrame (out.2[j.val]!) seed idx ⦄ := by
  apply WP.spec_mono (recover_batch_spec addresses openings positions)
  intro out hout j
  have lane := hout j.val j.isLt
  have root := recover_tree_native (addresses[j.val]!) (openings[j.val]!) (positions[j.val]!) seed idx
    (trees j) (leaves j) (hpositions j) (hframes j)
  dsimp only at root
  rw [← lane] at root
  exact root

end RustCrypto.ForsBatch
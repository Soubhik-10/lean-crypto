module
public import RustCrypto.Signing.Parallel.Forest.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- One actual assembly step writes the indexed opening and appends its root in canonical order. -/
@[step] theorem body_spec (trees : Trees) (roots : List U8)
    (serialized : Aeneas.Std.Array U8 4224#usize) (index : Usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (idx : Nat)
    (digest : Aeneas.Std.Array U8 34#usize)
    (hcorrect : InputsCorrect trees seed secret idx digest) (hindex : index.val < 24) :
    lean_sphincs.signing_tasks.fors_finish_loop.body trees roots serialized index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextRoots,nextSerialized,nextIndex) =>
          nextIndex.val = index.val+1 ∧
          ForsSigning.asBytes nextSerialized.val = (ForsSigning.asBytes serialized.val).take (176*index.val) ++
            (EthLib.Cryptography.Sphincs.treeOpeningBytes (ForsSigning.opening seed secret idx digest ⟨index.val,hindex⟩).1).toList ++
            (ForsSigning.asBytes serialized.val).drop (176*(index.val+1)) ∧
          ForsSigning.asBytes nextRoots = ForsSigning.asBytes roots ++
            (ForsSigning.opening seed secret idx digest ⟨index.val,hindex⟩).2.toList ⦄ := by
  unfold lean_sphincs.signing_tasks.fors_finish_loop.body
  simp only [lean_sphincs.params.FORS_TREES]
  have hrun : index < 24#usize := by scalar_tac
  rw [ite_eq_left hrun]
  step as ⟨root,opening,hrow⟩
  have hrowEq : (root,opening) = trees[index.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos trees.val index.val (by scalar_tac)]
    exact hrow
  have hinput := hcorrect ⟨index.val,hindex⟩
  rw [←hrowEq] at hinput
  rcases hinput with ⟨hroot,hopening⟩
  dsimp only at hroot hopening
  simp only [alloy_primitives.utils.Keccak256.update,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
  step with ForsSigning.opening_bytes_spec as ⟨size,hsize⟩
  have hsizeEq : size = 176#usize := by apply UScalar.eq_of_val_eq; exact hsize
  rw [hsizeEq]
  step as ⟨start,hstart⟩
  step as ⟨nextIndex,hnextIndex⟩
  step as ⟨finish,hfinish⟩
  step as ⟨sectionBytes,restore,hsection,hsectionLen,hrestore⟩
  simp only [lift,bind_ok]
  step as ⟨written,hwritten⟩
  case h =>
    have hlength : opening.to_slice.length = 176 := by
      simp [Aeneas.Std.Array.to_slice,Slice.length,Slice.from_val]
    rw [hsectionLen,hlength]
    scalar_tac
  have hstartVal : start.val = 176*index.val := by scalar_tac
  have hsectionBytes : (restore written).val = serialized.val.setSlice! start.val opening.val := by
    rw [hrestore,hwritten]
    simp only [Aeneas.Std.Array.to_slice,Slice.from_val]
  have hopeningLen : (ForsSigning.asBytes opening.val).length = 176 := by
    simp only [ForsSigning.asBytes,List.length_map]
    exact opening.property
  have hserializedLen : (ForsSigning.asBytes serialized.val).length = 4224 := by
    simp only [ForsSigning.asBytes,List.length_map]
    exact serialized.property
  refine ⟨hnextIndex,?_,?_⟩
  · rw [hsectionBytes]
    have hmap : ForsSigning.asBytes (serialized.val.setSlice! start.val opening.val) =
        (ForsSigning.asBytes serialized.val).setSlice! start.val (ForsSigning.asBytes opening.val) := by
      simp only [ForsSigning.asBytes,List.map_setSlice!]
    rw [hmap,overwrite_layout_any _ _ _ (by rw [hopeningLen,hserializedLen,hstartVal]; omega),
      hopeningLen,hstartVal,hopening]
    have hend : 176*index.val+176 = 176*(index.val+1) := by omega
    rw [hend]
    rfl
  · have hrootBytes : ForsSigning.asBytes root.val =
        (ForsSigning.opening seed secret idx digest ⟨index.val,hindex⟩).2.toList := by
      let kappa : Fin EthLib.Cryptography.Sphincs.Constants.FORS_TREES :=
        ⟨index.val,by simpa only [EthLib.Cryptography.Sphincs.Constants.FORS_TREES] using hindex⟩
      have hrootTyped : nativeNode root = (ForsSigning.opening seed secret idx digest kappa).2 := hroot
      have hbytesTyped : ForsSigning.asBytes root.val = (ForsSigning.opening seed secret idx digest kappa).2.toList := by
        simpa only [native_node_list,ForsSigning.asBytes] using congrArg Vector.toList hrootTyped
      exact hbytesTyped
    change ForsSigning.asBytes (roots ++ (Aeneas.Std.Array.to_slice root).val) = _
    simp only [ForsSigning.asBytes,List.map_append,Aeneas.Std.Array.to_slice,Slice.from_val]
    exact congrArg (fun tail => ForsSigning.asBytes roots ++ tail) hrootBytes

end RustCrypto.ParallelForest

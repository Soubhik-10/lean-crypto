module
public import RustCrypto.Fors.Scalar.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ForsBatch RustCrypto.ForsForest

@[step] theorem body_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) (index : Usize)
    (hi : index.val < 28) (hr : 198 ≤ reader.val.length) (hf : forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees_loop.body (ForsDigest.digestBytes digest) address reader roots index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextReader,nextRoots,nextIndex) =>
        nextIndex.val = index.val+1 ∧ nextReader.val = reader.val.drop 198 ∧
        forsFrame nextAddress seed idx ∧ ∃ root : Node,
          nativeNode root = Sphincs.Verification.forsTreeRecover (m := Id) LeanVM.Semantics.keccakF1600
            (nativeNode seed) idx ⟨index.val,hi⟩ (Sphincs.digestForsLeaves digest ⟨index.val,hi⟩)
            (nativeOpening (openingAt reader.val 0)) ∧ nextRoots = roots ++ root.val ⦄ := by
  let opening := openingAt reader.val 0
  let tree : Sphincs.ForsTreeIndex := ⟨index.val,hi⟩
  let leaf := Sphincs.digestForsLeaves digest tree
  unfold lean_sphincs.fors.recover_trees_loop.body
  have hrun : index < lean_sphincs.params.FORS_TREES := by
    simp only [lean_sphincs.params.FORS_TREES]
    scalar_tac
  simp only [ite_eq_left hrun,lean_sphincs.params.FORS_HEIGHT]
  step with ForsDigest.leaf_position_statement_spec digest index hi as ⟨pos,hpos⟩
  step with set_position_spec address 0#u32 pos as ⟨current,hcurrent⟩
  have hc : current = positioned address 0#u32 pos := by
    apply Aeneas.Std.Array.ext
    simpa only [positioned, Aeneas.Std.Array.from_val] using hcurrent
  rw [RustParser.take_success 18#usize reader (by scalar_tac)]
  simp only [Aeneas.Std.uncurry, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  rw [opening_first reader hr]
  step with hash_node_spec current (readNode opening 0) as ⟨node,next,hnode,hnext⟩
  let first := leafStep address opening pos
  have hn : node = first.1 := by
    apply Aeneas.Std.Array.ext
    simpa only [first, leafStep, Aeneas.Std.Array.from_val, hc] using hnode
  have ha : next = first.2 := by
    apply Aeneas.Std.Array.ext
    simpa only [first, leafStep, Aeneas.Std.Array.setSlice!_val, hc] using hnext
  step with Climb.climb_spec next (RustParser.readSuffix 18#usize reader) pos 10#u32 node
    as ⟨status,after,remaining,hclimb⟩
  have hw := recover_walk opening (reader.val.drop 198) 10 0 node pos next (RustParser.readSuffix 18#usize reader)
    rfl (opening_tail reader hr)
  change (status,after,remaining) = Climb.recover 10 0 next (RustParser.readSuffix 18#usize reader) pos node at hclimb
  rw [← hclimb] at hw
  dsimp only at hw
  obtain ⟨hs,haddr,hrem⟩ := hw
  rw [hs]
  simp only [alloy_primitives.utils.Keccak256.update,alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
  step as ⟨newI,hnewI⟩
  have href := recover_tree_native address opening pos seed idx tree leaf hpos hf
  dsimp only at href
  rw [hn,ha] at haddr ⊢
  exact ⟨hnewI,hrem,haddr ▸ href.2,_,href.1,rfl⟩

end RustCrypto.ForsScalar

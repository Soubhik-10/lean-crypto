module
public import RustCrypto.Tree.Cache.PathIndex
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

def pathNode (key : Sphincs.SigningKey) (leaf level : Nat) : Sphincs.Bytes :=
  if level < 10 then value key level ((leaf/2^level) ^^^ 1)
  else (surrogateBytes key.publicSeed key.seed).getD (level-10) []

@[step] theorem path_closure_spec (cache : lean_sphincs.tree.TopTree) (leaf : U32) (level : Usize)
    (key : Sphincs.SigningKey) (hleaf : leaf.val < 1024) (hlevel : level.val < 18) (hvalid : valid cache key) :
    lean_sphincs.tree.TopTree.path.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes18.call_mut (cache,leaf) level
      ⦃ out => nativeNode out.1 = pathNode key leaf.val level.val ∧ out.2 = (cache,leaf) ⦄ := by
  unfold lean_sphincs.tree.TopTree.path.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes18.call_mut
  by_cases hlow : level.val < 10
  · have hb : level < lean_sphincs.params.KEPT_HEIGHT := by simpa [lean_sphincs.params.KEPT_HEIGHT] using hlow
    simp only [ite_eq_left hb, pathNode, ite_eq_left hlow]
    have hmax := cache_index_bound
    have hbits := System.Platform.le_numBits
    step as ⟨leafIndex,hleafIndex⟩
    have hl : leafIndex.val = leaf.val := by scalar_tac
    step with top_leaves_spec as ⟨limit,hlimit⟩
    rw [hlimit]
    step as ⟨sum,hsum⟩
    have hv : sum.val = 1024+leaf.val := by scalar_tac
    step as ⟨shifted,hshifted⟩
    have hs : shifted.val = (1024+leaf.val)/2^level.val := by
      rw [hshifted,hv,Nat.shiftRight_eq_div_pow]
    step as ⟨index,hindex⟩
    have hx : index.val = width level.val+((leaf.val/2^level.val) ^^^ 1) := by
      rw [hindex,UScalar.val_xor,show (1#usize).val = 1 from rfl,hs,heap_path_index leaf.val level.val hlow]
    have hsb := sibling_bound leaf.val level.val hleaf hlow
    have hw := width_bounded level.val
    have hib : index.val < 2048 := by omega
    step as ⟨node,hnode⟩
    have hn : node = cache.nodes[index.val]! := by
      rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos cache.nodes.val index.val (by scalar_tac)]
      exact hnode
    refine ⟨?_,rfl⟩
    rw [hn,hx]
    exact hvalid.1 level.val (by omega) ((leaf.val/2^level.val) ^^^ 1) hsb

  · have hb : ¬level < lean_sphincs.params.KEPT_HEIGHT := by simpa [lean_sphincs.params.KEPT_HEIGHT] using hlow
    simp only [ite_eq_right hb]
    simp only [pathNode, ite_eq_right hlow, lean_sphincs.params.KEPT_HEIGHT]
    step as ⟨index,hi⟩
    step as ⟨item,hitem⟩
    refine ⟨?_,rfl⟩
    have he : item = cache.surrogates[index.val]! := by
      rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by scalar_tac)]
      exact hitem
    rw [he, hvalid.2.2 index.val (by omega), hi]

@[step] theorem path_array_spec (cache : lean_sphincs.tree.TopTree) (leaf : U32)
    (key : Sphincs.SigningKey) (hleaf : leaf.val < 1024) (hvalid : valid cache key) :
    lean_sphincs.tree.TopTree.path cache leaf ⦃ out =>
      ∀ j < 18, nativeNode (out[j]!) = pathNode key leaf.val j ⦄ := by
  unfold lean_sphincs.tree.TopTree.path
  apply core.array.from_fn.spec_stateless_getElem! _ _ _ (fun level (node : Node) =>
    nativeNode node = pathNode key leaf.val level)
  intro level hlevel
  exact path_closure_spec cache leaf level key hleaf hlevel hvalid

/-- Ten kept siblings followed by the eight upper surrogates in public signing order. -/
@[step] theorem path_statement_spec (cache : lean_sphincs.tree.TopTree) (leaf : U32)
    (key : Sphincs.SigningKey) (hleaf : leaf.val < 1024) (hvalid : valid cache key) :
    lean_sphincs.tree.TopTree.path cache leaf ⦃ out => out.val.map nativeNode =
      (List.range 10).map (fun z => BuildRoot.levelNode (BuildRoot.treeLevels key 2 0 10)
        z ((leaf.val/2^z) ^^^ 1)) ++ surrogateBytes key.publicSeed key.seed ⦄ := by
  apply WP.spec_mono (path_array_spec cache leaf key hleaf hvalid)
  intro path hpath
  apply List.ext_getElem
  · simp only [List.length_map, List.length_append, List.length_range, surrogate_count]
    exact path.property
  · intro j hj hother
    have hj18 : j < 18 := by scalar_tac
    rw [List.getElem_map]
    have h := hpath j hj18
    rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos path.val j (by scalar_tac)] at h
    rw [h]
    by_cases hlow : j < 10
    · rw [pathNode, ite_eq_left hlow, List.getElem_append_left (by simpa using hlow), List.getElem_map, List.getElem_range]
      unfold value
      exact (BuildRoot.tree_levels_at key 2 0 10 j _ (by omega) (sibling_bound leaf.val j hleaf hlow)).symm
    · rw [pathNode, ite_eq_right hlow, List.getElem_append_right (by simp; omega)]
      simp only [List.length_map, List.length_range]
      exact List.getD_eq_getElem _ _ (by rw [surrogate_count]; omega)

end RustCrypto.TopCache

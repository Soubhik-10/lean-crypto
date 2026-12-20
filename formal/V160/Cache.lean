module
public import LeanSphincs.Path
public import V160.Roots

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

private theorem top_leaves_spec : tree.TOP_LEAVES ⦃ out => out = 1024#usize ⦄ := by
  unfold tree.TOP_LEAVES
  simp only [params.KEPT_HEIGHT]
  have hbits := System.Platform.le_numBits
  step as ⟨result,hresult⟩
  apply UScalar.eq_of_val_eq
  norm_num [Nat.shiftLeft_eq] at hresult
  have hsize : 1024 < Usize.size := by
    have hp : 2^32 ≤ 2^System.Platform.numBits := Nat.pow_le_pow_right (by decide) hbits
    norm_num1 at hp
    simpa only [Usize.size,Usize.numBits,UScalarTy.numBits] using (show 1024 < 2^System.Platform.numBits by omega)
  rw [Nat.mod_eq_of_lt hsize] at hresult
  scalar_tac

/-- Heap slot one stores the final root. Only levels zero through nine are
    used for the lower half of the path. -/
def CacheMatches (cache : tree.TopTree) (sk : Spec.SecretKey) : Prop :=
  (∀ z < 10, ∀ j < 2^(10-z),
    native (cache.nodes.val[2^(10-z)+j]!).val = (sk.kept.getD z []).getD j []) ∧
  cache.surrogates.val.map (fun node => native node.val) = sk.surrogates

private theorem sibling_slot (leaf z : Nat) (hl : leaf < 1024) (hz : z < 10) :
    ((1024 + leaf) / 2^z) ^^^ 1 = 2^(10-z) + ((leaf / 2^z) ^^^ 1) ∧
      (leaf / 2^z) ^^^ 1 < 2^(10-z) := by
  have hp : 2^z * 2^(10-z) = 1024 := by rw [←Nat.pow_add, show z+(10-z) = 10 by omega]
  have he : 2^(10-z) = 2 * 2^(9-z) := by
    rw [show 10-z = 9-z+1 by omega, Nat.pow_succ, Nat.mul_comm]
  have hd : (1024+leaf)/2^z = 2^(10-z)+leaf/2^z := by
    rw [← hp, Nat.mul_add_div (by positivity)]
  have lo : leaf/2^z < 2^(10-z) := by
    rw [Nat.div_lt_iff_lt_mul (by positivity), Nat.mul_comm, hp]
    exact hl
  rw [hd,he]
  rw [he] at lo
  have even (b i : Nat) : (2*b+i) ^^^ 1 = 2*b+(i ^^^ 1) := by
    have hq : ((2*b+i) ^^^ 1)/2 = b+(i ^^^ 1)/2 := by simp [Nat.xor_div_two]; omega
    have hr : ((2*b+i) ^^^ 1)%2 = 1 ↔ (i ^^^ 1)%2 = 1 := by
      rw [Nat.xor_mod_two_eq_one, Nat.xor_mod_two_eq_one]
      omega
    omega
  have h : ((leaf/2^z) ^^^ 1)/2 = (leaf/2^z)/2 := by simp [Nat.xor_div_two]
  exact ⟨even _ _, by omega⟩

private theorem cache_path (cache : tree.TopTree) (sk : Spec.SecretKey)
    (leaf : U32) (hl : leaf.val < 1024) (hcache : CacheMatches cache sk) :
    tree.TopTree.path cache leaf ⦃ out => out.val.map (fun node => native node.val) =
      path sk.kept leaf.val 10 ++ sk.surrogates ⦄ := by
  let siblings := path sk.kept leaf.val 10 ++ sk.surrogates
  have hlen : sk.surrogates.length = 10 := by rw [← hcache.2]; simp
  have hcount : siblings.length = 20 := by simp [siblings, path, hlen]
  have entry : tree.TopTree.path cache leaf ⦃ out =>
      ∀ j < 20, native (out[j]!).val = siblings.getD j [] ⦄ := by
    unfold tree.TopTree.path
    refine core.array.from_fn.spec_stateless_getElem! 20#usize
      tree.TopTree.path.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes20 (cache,leaf)
      (fun level (node : Block 20#usize) => native node.val = siblings.getD level []) ?_
    intro level hlevel
    simp only [tree.TopTree.path.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes20.call_mut]
    change level.val < 20 at hlevel
    rw [List.getD_eq_getElem _ _ (by omega)]
    by_cases low : level.val < 10
    · have hb : level < params.KEPT_HEIGHT := by simpa [params.KEPT_HEIGHT] using low
      simp only [ite_eq_left hb]
      have hbits := System.Platform.le_numBits
      step as ⟨i,hi⟩
      have hi' : i.val = leaf.val := by scalar_tac
      step with top_leaves_spec as ⟨limit,hm⟩
      rw [hm]
      step as ⟨sum,hs⟩
      have hv : sum.val = 1024 + leaf.val := by scalar_tac
      step as ⟨shifted,hsh⟩
      step as ⟨idx,hidx⟩
      obtain ⟨slot,bound⟩ := sibling_slot _ _ hl low
      have hx : idx.val = 2^(10-level.val) + ((leaf.val/2^level.val) ^^^ 1) := by
        rw [hidx, UScalar.val_xor, show (1#usize).val = 1 from rfl, hsh, hv, Nat.shiftRight_eq_div_pow, slot]
      have hw : 2^(10-level.val) ≤ 1024 := Nat.pow_le_pow_right (by decide) (by omega : 10-level.val ≤ 10)
      have hbnd : idx.val < 2048 := by omega
      step as ⟨node,hn⟩
      have he : node = cache.nodes.val[idx.val]! := by
        rw [getElem!_pos _ _ (by scalar_tac)]
        exact hn
      refine ⟨?_,rfl⟩
      unfold siblings path
      rw [he, hx, hcache.1 _ low _ bound, List.getElem_append_left (by simpa using low),
        List.getElem_map, List.getElem_range]
    · have hb : ¬level < params.KEPT_HEIGHT := by simpa [params.KEPT_HEIGHT] using low
      simp only [ite_eq_right hb]
      simp only [params.KEPT_HEIGHT]
      step as ⟨i,hi⟩
      step as ⟨node,hn⟩
      refine ⟨?_,rfl⟩
      unfold siblings path
      rw [List.getElem_append_right (by simp; omega)]
      simp only [List.length_map,List.length_range]
      have hitem := congrArg (fun xs => xs.getD i.val []) hcache.2
      simp only [List.getD_eq_getElem _ _ (by simp; omega : i.val < (cache.surrogates.val.map (fun node => native node.val)).length),
        List.getElem_map, List.getD_eq_getElem _ _ (by omega : i.val < sk.surrogates.length)] at hitem
      rw [hn, hitem]
      simp only [hi]
  apply WP.spec_mono entry
  intro nodes h
  apply List.ext_getElem
  · simp [path, hlen]
  · intro j hj hj'
    rw [List.getElem_map]
    have hs := h j (by scalar_tac)
    rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by scalar_tac),
      List.getD_eq_getElem _ _ hj'] at hs
    exact hs

/-- Read the actual cached path and serialize all twenty nodes into the
    top layer's 400-byte suffix. -/
theorem write_top_path (cache : tree.TopTree) (sk : Spec.SecretKey) (leaf : U32)
    (out : Slice U8) (hl : leaf.val < 1024) (hcache : CacheMatches cache sk)
    (ho : out.val.length = 400) :
    (do let nodes ← tree.TopTree.path cache leaf
        signature.write_nodes out nodes) ⦃ result =>
      native result.val = (path sk.kept leaf.val 10).flatten ++ sk.surrogates.flatten ⦄ := by
  step with cache_path cache sk leaf hl hcache as ⟨nodes,hpath⟩
  apply WP.spec_mono (write_path nodes out 20 (by decide) ho)
  intro result hr
  rw [hr, List.take_of_length_le (by simp), ← List.flatten_append, ← hpath]
  rw [native, List.map_flatMap, List.flatMap_def]
  rfl

end V160.Source

module
public import RustCrypto.Verification.Message.IndexBridge
public import RustCrypto.Wots.Chain
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge
set_option maxHeartbeats 1000000

theorem raw_tree_bound (digest : Aeneas.Std.Array U8 32#usize) : rawTree digest < 2^23 := Nat.mod_lt _ (by decide)

theorem raw_leaf_bound (digest : Aeneas.Std.Array U8 32#usize) : rawLeaf digest < 32 := Nat.mod_lt _ (by decide)

/-- A beta.3 signature uses a 28-bit bottom index, including the five leaf bits. -/
theorem digest_index_bound (digest : Aeneas.Std.Array U8 32#usize) :
    (Implementation.digestFields (AddressBridge.native digest).toList).1 < 2^28 := by
  rw [digest_index_native]
  have := raw_tree_bound digest
  have := raw_leaf_bound digest
  omega

theorem masked_tree_val (a b c : U8) :
    ((core.num.U32.from_be_bytes (Aeneas.Std.Array.make 4#usize [0#u8,a,b,c])) &&& 8388607#u32).val =
      (65536*a.val + 256*b.val + c.val) % 2^23 := by
  rw [UScalar.val_and,ForsDigest.field24_val]
  exact Nat.and_two_pow_sub_one_eq_mod _ 23

theorem merge_index_spec (tree leaf : U32) (htree : tree.val < 2^23) (hleaf : leaf.val < 32) :
    (do let shifted ← tree <<< 5#u32
        ok (core.convert.num.FromU64U32.from (shifted ||| leaf))) ⦃ out => out.val = tree.val*32 + leaf.val ⦄ := by
  step with U32.ShiftLeft_spec tree 5#u32 (by decide) as ⟨shifted,hshifted⟩
  have hs : shifted.val = tree.val * 32 := by
    norm_num [Nat.shiftLeft_eq,U32.size,U32.numBits,UScalarTy.numBits] at hshifted
    omega
  simp only [core.convert.num.FromU64U32.from_val_eq,UScalar.val_or,hs,Nat.mul_comm tree.val 32]
  exact (Nat.two_pow_add_eq_or_of_lt (show leaf.val < 2^5 from hleaf) tree.val).symm

@[step] theorem digest_index_spec (d : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.params.digest_index d ⦃ out => out.val = (Implementation.digestFields (AddressBridge.native d).toList).1 ⦄ := by
  rw [digest_index_native]
  unfold lean_sphincs.params.digest_index
  have bytes : lean_sphincs.params.FORS_DIGEST_BYTES ⦃ out => out = 20#usize ⦄ := by
    unfold lean_sphincs.params.FORS_DIGEST_BYTES
    simp only [lean_sphincs.params.FORS_TREES, lean_sphincs.params.FORS_HEIGHT]
    step*
    apply UScalar.eq_of_val_eq
    simp_all [Nat.ceilDiv_eq_add_pred_div]
  apply WP.spec_bind bytes
  rintro _ rfl
  have h0 : lean_sphincs.params.LAYER_HEIGHTS.index_usize 0#usize = .ok 5#u32 := by with_unfolding_all rfl
  have h1 : lean_sphincs.params.LAYER_HEIGHTS.index_usize 1#usize = .ok 5#u32 := by with_unfolding_all rfl
  have h2 : lean_sphincs.params.LAYER_HEIGHTS.index_usize 2#usize = .ok 18#u32 := by with_unfolding_all rfl
  have mt : (1#u32 <<< 23#u32 : Result U32) = .ok 8388608#u32 := by rfl
  have ml : (1#u32 <<< 5#u32 : Result U32) = .ok 32#u32 := by rfl
  have st : (8388608#u32 - 1#u32 : Result U32) = .ok 8388607#u32 := by rfl
  have sl : (32#u32 - 1#u32 : Result U32) = .ok 31#u32 := by rfl
  simp only [h0, h1, h2, bind_ok]
  step as ⟨a, ha⟩
  step as ⟨p, hp⟩
  step as ⟨b, hb⟩
  step as ⟨q, hq⟩
  step as ⟨c, hc⟩
  step as ⟨word, hw⟩
  step as ⟨height, he⟩
  have hheight : height = 23#u32 := by scalar_tac
  subst height
  simp only [mt, ml, st, sl, bind_ok]
  step as ⟨tree, ht, _⟩
  step as ⟨t, hpos⟩
  step as ⟨low, hlo⟩
  step as ⟨wide, hwide⟩
  step as ⟨leaf, hl, _⟩
  have htree : tree.val = rawTree d := by
    rw [ht, UScalar.val_and, hw, ha, hb, hc]
    simp [rawTree, getElem!_pos, hp, hq]
    exact Nat.and_two_pow_sub_one_eq_mod _ 23
  have hleaf : leaf.val = rawLeaf d := by
    rw [hl, UScalar.val_and, hwide, hlo]
    simp [rawLeaf, getElem!_pos, hpos]
    exact Nat.and_two_pow_sub_one_eq_mod _ 5
  rw [← htree, ← hleaf]
  simpa only [lift,bind_ok] using merge_index_spec tree leaf
    (htree ▸ raw_tree_bound d) (hleaf ▸ raw_leaf_bound d)

end RustCrypto.MessageHashBridge

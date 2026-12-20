module
public import LeanSphincs.Layer
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig

set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
attribute [local irreducible] run Spec.wotsCounter Spec.position

private theorem take_layer (index : U64) (height : U32) (h : height = 5#u32 ∨ height = 20#u32) :
    lean_sphincs.params.take_layer index height ⦃ pair =>
      pair.1.val = index.val % 2^height.val ∧ pair.2.val = index.val / 2^height.val ⦄ := by
  rcases h with rfl | rfl <;> unfold lean_sphincs.params.take_layer <;> step*
  all_goals
    norm_num [Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, U64.size, U64.numBits,
      UScalarTy.numBits] at i_post index1_post
    norm_num [i_post] at i1_post
    simp only [UScalar.val_and, i1_post] at i2_post
    refine ⟨?_, index1_post⟩
    rw [leaf_post, UScalar.cast_val_eq, i2_post]
  · have mask : index.val &&& 31 = index.val % 32 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod index.val 5
    norm_num [mask, UScalarTy.numBits]
    omega
  · have mask : index.val &&& 1048575 = index.val % 1048576 := by
      simpa using Nat.and_two_pow_sub_one_eq_mod index.val 20
    norm_num [mask, UScalarTy.numBits]
    omega

/-- The index remaining at the start of a layer splits at that layer's height. -/
theorem layer_position (index : U64) (idx : Nat) (stage : Usize) (hs : stage.val < 3)
    (hi : index.val = idx / 2^(Spec.LAYERS.take stage.val).sum)
    (height : U32) (he : height = params.LAYER_HEIGHTS.val[stage.val]!) :
    lean_sphincs.params.take_layer index height ⦃ pair =>
      height.val ≤ 20 ∧ pair.1.val = (Spec.position idx stage.val).2 ∧
      pair.2.val = (Spec.position idx stage.val).1 ⦄ := by
  have heights : params.LAYER_HEIGHTS.val = [5#u32, 5#u32, 20#u32] := by with_unfolding_all rfl
  have choices : height = 5#u32 ∨ height = 20#u32 := by
    rw [he, heights]
    generalize stage.val = j at hs ⊢
    interval_cases j <;> decide
  have hv : height.val = Spec.LAYERS.getD stage.val 0 := by
    rw [he, heights]
    generalize stage.val = j at hs ⊢
    interval_cases j <;> rfl
  apply WP.spec_mono (take_layer index height choices)
  rintro ⟨lf,tr⟩ ⟨hl,ht⟩
  dsimp only at hl ht ⊢
  refine ⟨by rcases choices with rfl | rfl <;> decide, ?_, ?_⟩
  · rw [hl, hv, hi, Spec.position]
  · rw [ht, hv, hi, Spec.position]

private theorem wots_size : params.WOTS_BYTES ⦃ out => out = 804#usize ⦄ := by
  unfold params.WOTS_BYTES
  simp only [params.WOTS_CHAINS, params.NODE_BYTES]
  step*

/-- The three signing layers start after the randomizer, FORS and preceding
    904-byte short layers. A failed search exits the loop with its exact layer. -/
theorem counter_exhausted (seed : Block 32#usize) (limit : U64) (top : tree.TopTree)
    (a : hash.HashContext) (index : U64) (buf : Block 6772#usize) (node : Block 20#usize)
    (off stage : Usize) (idx : Nat) (hs : stage.val < 3) (hl : limit.val ≤ 2^32)
    (ho : off.val = 3760 + stage.val * 904)
    (hi : index.val = idx / 2^(Spec.LAYERS.take stage.val).sum)
    (h : run (Spec.wotsCounter (native (a.val.take 20)) stage.val
      (Spec.position idx stage.val).1 (Spec.position idx stage.val).2
      (native node.val) limit.val 0) = none) :
    signing.sign_prepared_loop seed limit top a index buf node off stage ⦃ result =>
      result = .Err (.CounterExhausted (UScalar.cast .U8 stage)) ⦄ := by
  unfold signing.sign_prepared_loop
  apply loop.spec_decr_nat (fun _ => 0) (fun s => s = (a,index,buf,node,off,stage))
  · rintro _ rfl
    have hrun : stage < Slice.len (Aeneas.Std.Array.to_slice params.LAYER_HEIGHTS) := by
      simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val]
      scalar_tac
    unfold signing.sign_prepared_loop.body
    simp only [lift,bind_ok,ite_eq_left hrun]
    step as ⟨height,hh⟩
    have he : height = params.LAYER_HEIGHTS.val[stage.val]! := by
      rw [getElem!_pos _ stage.val (by scalar_tac)]
      exact hh
    step with layer_position index idx stage hs hi height he as ⟨leaf,tr,hheight,hleaf,htr⟩
    step with set_tree as ⟨addr,haddr⟩
    have sc : (UScalar.cast .U32 stage).val = stage.val := by scalar_tac
    rw [sc,htr] at haddr
    have hc : (UScalar.cast .Usize height).val = height.val := by
      rw [UScalar.cast_val_eq]
      exact Nat.mod_eq_of_lt (by have hp := System.Platform.numBits_eq; cases hp <;> scalar_tac)
    simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
      lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
    step as ⟨size,hsize⟩
    step with wots_size as ⟨sz,hsz⟩
    rw [hsz]
    step as ⟨len,hlen⟩
    step as ⟨last,hlast⟩
    step as ⟨output,restore,houtput,houtputLen,hrestore⟩
    step as ⟨w,restoreWots,hw,hwl,hwback⟩
    · change 804 ≤ output.length
      omega
    rw [← hleaf] at h
    step with wots_exhausted addr seed leaf node w limit hl _ _ _ haddr h as ⟨status,_,_,herr,_⟩
    rw [herr]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    step*
  · rfl

end V160.Source

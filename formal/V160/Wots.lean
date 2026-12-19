module
public import LeanSphincs.Contracts
import all V160.Digest
@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 HashSig
set_option maxHeartbeats 1000000

private theorem nibble (xs : Bytes) (i : Nat) (hi : i / 2 < xs.length) (bound : i < 40) :
    (base2b xs 4 40)[i]! = xs[i / 2].toNat / 2^(4-4*(i%2)) % 16 := by
  have ht := shift_suffix (xs.take (i/2+1)) (xs.drop (i/2+1))
  rw [List.take_append_drop, List.length_drop, List.take_succ_eq_append_getElem hi] at ht
  have h : 8*xs.length - 4*(i+1) = 8*(xs.length-(i/2+1))+(4-4*(i%2)) := by omega
  rw [base2b, getElem!_pos _ _ (by simp; omega), List.getElem_map, List.getElem_range,
    h, Nat.pow_add, ← Nat.div_div_eq_div_mul, ht]
  simp only [ofBigEndian, List.foldl_append, List.foldl_cons, List.foldl_nil]
  rcases (show i%2=0 ∨ i%2=1 by omega) with h|h <;> rw [h] <;> norm_num <;> omega

private theorem extract (code : Block 20#usize) (xs : Bytes) (hlen : xs.length = 32)
    (hcode : native code.val = xs.take 20) :
    core.array.from_fn 40#usize
      wots.codeword.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 code ⦃ out =>
        out.val.map UScalar.val = base2b xs 4 40 ⦄ := by
  apply WP.spec_mono (core.array.from_fn.spec_stateless_getElem! 40#usize
    wots.codeword.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8 code
    (fun i value => value.val = (base2b xs 4 40)[i]!) ?_)
  · intro digits he
    apply List.ext_getElem
    · simp [base2b]
    · intro i hi hj
      rw [List.getElem_map]
      have hd := he i (by simpa [base2b] using hj)
      rwa [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos digits.val i (by simpa using hi),
        getElem!_pos (base2b xs 4 40) i hj] at hd
  intro j hj
  have hi : j.val < 40 := by simpa using hj
  have hk : j.val / 2 < code.val.length := by have len : code.val.length = 20 := code.property; omega
  have hb := congrArg (fun (l : Bytes) => l[j.val/2]!) hcode
  have hm : j.val / 2 < (native code.val).length := by simpa [native] using hk
  rw [getElem!_pos (native code.val) (j.val/2) hm,
    getElem!_pos (xs.take 20) (j.val/2) (by simp [hlen]; omega), List.getElem_take] at hb
  simp only [native, List.getElem_map] at hb
  simp only [wots.codeword.closure.Insts.CoreOpsFunctionFnMutTupleUsizeU8.call_mut]
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray,
    core.array.Array.index, core.ops.index.IndexSlice,
    core.slice.index.SliceIndexUsizeSlice, core.slice.index.Slice.index, core.slice.index.Usize.index]
  step*
  have mask (v : Nat) : v &&& 15 = v % 16 := Nat.and_two_pow_sub_one_eq_mod v 4
  rw [nibble xs j.val (by omega) hi, ← hb]
  clear hb
  simp_all [UScalar.val_and, Nat.shiftRight_eq_div_pow]

@[local step] private theorem widen (value : U8) :
    lift (core.convert.num.FromU16U8.from value) ⦃ out => out.val = value.val ⦄ := by
  simp only [lift, WP.spec_ok]
  exact core.convert.num.FromU16U8.from_val_eq value

private theorem sum_digits (digits : Block 40#usize) :
    wots.codeword_loop digits 0#u16 0#usize ⦃ out => out.val = (digits.val.map UScalar.val).sum ⦄ := by
  unfold wots.codeword_loop
  apply loop.spec_decr_nat
    (fun state : U16 × Usize => 40 - state.2.val)
    (fun state : U16 × Usize => state.2.val ≤ 40 ∧ state.1.val ≤ 255 * state.2.val ∧
      state.1.val = ((digits.val.take state.2.val).map UScalar.val).sum)
  · rintro ⟨current, j⟩ ⟨hj, hbound, hcurrent⟩
    dsimp only at hj hbound hcurrent ⊢
    unfold wots.codeword_loop.body
    simp only [params.WOTS_CHAINS]
    by_cases hrun : j.val < 40
    · have hbranch : j < 40#usize := by scalar_tac
      have hindex : j.val < digits.val.length := by simpa using hrun
      simp only [ite_eq_left hbranch]
      step*
      refine ⟨by scalar_tac, by scalar_tac, ?_, by scalar_tac⟩
      rw [i3_post, List.take_succ_eq_append_getElem hindex]
      simp_all
    · have hstop : ¬ j < 40#usize := by scalar_tac
      have hdone : j.val = 40 := by omega
      simpa [hstop, WP.spec_ok, hdone, List.take_of_length_le] using hcurrent
  · simp

theorem codeword (code : Block 20#usize) (xs : Bytes) (hlen : xs.length = 32)
    (hcode : native code.val = xs.take 20) :
    wots.codeword code ⦃ out =>
      let ds := base2b xs 4 40
      out.map (fun a => a.val.map UScalar.val) = if ds.sum = Sphincs.targetSum then some ds else none ⦄ := by
  unfold wots.codeword
  step with extract code xs hlen hcode
  step with sum_digits
  simp_all [params.TARGET_SUM, UScalar.eq_equiv, Sphincs.targetSum]
  split <;> simp_all [WP.spec_ok]

end V160.Source

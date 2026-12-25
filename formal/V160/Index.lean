module
public import LeanSphincs.Funs
public import V160.Encoding
import all V160.Digest
import Mathlib.Tactic.IntervalCases
@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 HashSig
set_option maxHeartbeats 2000000

private theorem word32 (a b c d : U8) :
    (core.num.U32.from_be_bytes (Aeneas.Std.Array.make 4#usize [a,b,c,d])).val =
    16777216*a.val + 65536*b.val + 256*c.val + d.val := by
  have h : BitVec.fromLEBytes [d.bv,c.bv,b.bv,a.bv] = (a.bv ++ b.bv ++ c.bv ++ d.bv) := by
    apply BitVec.eq_of_getLsbD_eq
    intro i hi
    have hi32 : i < 32 := by simpa using hi
    interval_cases i <;> simp only [BitVec.getLsbD_append] <;> simp [BitVec.fromLEBytes]
  change (BitVec.fromLEBytes [d.bv,c.bv,b.bv,a.bv]).toNat = _
  rw [h]
  simp only [BitVec.toNat_append_eq_mul_add]
  change ((a.val*256+b.val)*256+c.val)*256+d.val = _
  omega

/-- The first 170 bits are reserved for FORS. The bottom index reads the low
    25 bits of the next four complete bytes and the low five bits of byte 26. -/
theorem digest_index (d : Aeneas.Std.Array U8 32#usize) :
    params.digest_index d ⦃ out =>
      let xs := d.val.map fun b => UInt8.ofBitVec b.bv
      out.val = ofBigEndian ((xs.drop 22).take 4) % 2^25 * 32 + (xs.getD 26 0).toNat % 32 ⦄ := by
  have width : params.FORS_DIGEST_BYTES ⦃ out => out = 22#usize ⦄ := by
    unfold params.FORS_DIGEST_BYTES
    simp only [params.FORS_TREES, params.FORS_HEIGHT]
    step*
    apply UScalar.eq_of_val_eq
    simp_all [Nat.ceilDiv_eq_add_pred_div]
  have h0 : params.LAYER_HEIGHTS.index_usize 0#usize = .ok 5#u32 := by with_unfolding_all rfl
  have h1 : params.LAYER_HEIGHTS.index_usize 1#usize = .ok 5#u32 := by with_unfolding_all rfl
  have h2 : params.LAYER_HEIGHTS.index_usize 2#usize = .ok 20#u32 := by with_unfolding_all rfl
  unfold params.digest_index
  apply WP.spec_bind width
  rintro _ rfl
  simp only [h0, h1, h2, bind_ok]
  step*
  have v : i8.val = 16777216*i1.val + 65536*i3.val + 256*i5.val + i7.val := by
    rw [← word32]
    exact congrArg BitVec.toNat i8_post
  have mt : i13.val = 2^25-1 := by
    norm_num [Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits, i11_post] at i12_post
    omega
  have ht : tree.val = i8.val % 2^25 := by
    rw [tree_post, UScalar.val_and, mt, Nat.and_two_pow_sub_one_eq_mod]
  have bound : tree.val < 2^25 := ht ▸ Nat.mod_lt _ (by decide)
  have hl : (1#u32 <<< 5#u32 : Result U32) = .ok 32#u32 := by rfl
  have sl : (32#u32 - 1#u32 : Result U32) = .ok 31#u32 := by rfl
  simp only [lift, hl, sl, bind_ok]
  step with U32.ShiftLeft_spec tree 5#u32 (by decide) as ⟨shifted,hshift⟩
  have hv : shifted.val = tree.val * 32 := by
    norm_num [Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits] at hshift
    omega
  simp only [core.convert.num.FromU64U32.from_val_eq, UScalar.val_or, UScalar.val_and,
    core.convert.num.FromU32U8.from_val_eq, hv]
  have merge : tree.val * 32 ||| (i15.val &&& 31) = tree.val * 32 + i15.val % 32 := by
    rw [show i15.val &&& 31 = i15.val % 32 from Nat.and_two_pow_sub_one_eq_mod _ 5,
      Nat.mul_comm tree.val 32]
    exact (Nat.two_pow_add_eq_or_of_lt (show i15.val % 32 < 2^5 from Nat.mod_lt _ (by decide)) tree.val).symm
  change tree.val * 32 ||| (i15.val &&& 31) = _
  rw [merge, ht, v, i1_post, i3_post, i5_post, i7_post, i15_post]
  have len : d.val.length = 32 := d.property
  have fields : (d.val.drop 22).take 4 = [d.val[22],d.val[23],d.val[24],d.val[25]] := by
    rw [List.drop_eq_getElem_cons (show 22 < d.val.length by omega),
      List.drop_eq_getElem_cons (show 23 < d.val.length by omega),
      List.drop_eq_getElem_cons (show 24 < d.val.length by omega),
      List.drop_eq_getElem_cons (show 25 < d.val.length by omega)]
    rfl
  simp [← List.map_drop, ← List.map_take, fields, ofBigEndian, List.getD_eq_getElem?_getD,
    i2_post, i4_post, i6_post, i14_post]
  omega

private theorem fors_field (d : Aeneas.Std.Array U8 32#usize) (k : Nat) (hk : k < 17) :
    let xs := d.val.map fun b => UInt8.ofBitVec b.bv
    let i := k * 10 / 8
    (base2b xs 10 17)[k]! =
      (65536*d.val[i]!.val + 256*d.val[i+1]!.val + d.val[i+2]!.val) / 2^(14-k*10%8) % 1024 := by
  intro xs i
  have len : xs.length = 32 := by simp [xs]
  have hd : d.val.length = 32 := d.property
  have hp : i+2 < xs.length := by unfold i; omega
  have top := V160.shift_suffix (xs.take (i+2)) (xs.drop (i+2))
  rw [List.take_append_drop, List.length_drop] at top
  have step : ofBigEndian (xs.take (i+2)) =
      256*(256*ofBigEndian (xs.take i) + d.val[i]!.val) + d.val[i+1]!.val := by
    rw [List.take_succ_eq_append_getElem (show i+1 < xs.length by omega),
        List.take_succ_eq_append_getElem (show i < xs.length by omega)]
    rw [getElem!_pos d.val i (by omega), getElem!_pos d.val (i+1) (by omega)]
    simp [ofBigEndian, List.foldl_append, xs]
  rw [base2b, getElem!_pos _ _ (by simpa using hk), List.getElem_map, List.getElem_range]
  have e : 8*xs.length - 10*(k+1) = 8*(xs.length-(i+2))+(6-k*10%8) := by
    unfold i
    omega
  rw [e, Nat.pow_add, ← Nat.div_div_eq_div_mul, top, step]
  have last : d.val[i+2]!.val < 256 := d.val[i+2]!.bv.isLt
  have offsets : k*10%8 = 0 ∨ k*10%8 = 2 ∨ k*10%8 = 4 ∨ k*10%8 = 6 := by omega
  rcases offsets with h|h|h|h <;> rw [h] <;> norm_num at last ⊢ <;> omega

theorem fors_position (d : Aeneas.Std.Array U8 32#usize) (k : Usize) (hk : k.val < 17) :
    fors.leaf_position d k ⦃ out =>
      out.val = k.val*1024 + (base2b (d.val.map fun b => UInt8.ofBitVec b.bv) 10 17)[k.val]! ⦄ := by
  unfold fors.leaf_position
  simp only [params.FORS_HEIGHT]
  step*
  have loc : «at».val = k.val*10/8 := by scalar_tac
  have off : i9.val = 14-k.val*10%8 := by scalar_tac
  have mask : i12.val = 2^10-1 := by scalar_tac
  have fieldVal : field.val = 65536*i1.val + 256*i3.val + i5.val := by
    have h := word32 0#u8 i1 i3 i5
    simp only [show (0#u8).val = 0 from rfl, Nat.mul_zero, Nat.zero_add] at h
    rw [← h]
    exact congrArg BitVec.toNat field_post
  have he : leaf.val = (base2b (d.val.map fun b => UInt8.ofBitVec b.bv) 10 17)[k.val]! := by
    rw [leaf_post, UScalar.val_and, mask, Nat.and_two_pow_sub_one_eq_mod,
      i10_post, fieldVal, Nat.shiftRight_eq_div_pow, off, fors_field d k.val hk]
    rw [i1_post, i3_post, i5_post, ← getElem!_pos d.val «at».val (by scalar_tac),
      ← getElem!_pos d.val i2.val (by scalar_tac), ← getElem!_pos d.val i4.val (by scalar_tac),
      i2_post, i4_post, loc]
  have small : leaf.val < 2^10 := by
    rw [he, fors_field d k.val hk]
    exact Nat.mod_lt _ (by decide)
  have wide : i14.val = 2^10*k.val := by
    norm_num [Nat.shiftLeft_eq, U32.size, U32.numBits, UScalarTy.numBits] at i14_post
    scalar_tac
  rw [UScalar.val_or, wide, ← Nat.two_pow_add_eq_or_of_lt small k.val, he]
  rw [Nat.mul_comm]

end V160.Source

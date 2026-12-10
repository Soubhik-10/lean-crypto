module
public import RustCrypto.Wots.Encoding.Codeword
public import Implementation.Algorithms
public import RustCrypto.Common.BigEndian
public import Mathlib.Tactic.NormNum
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Codeword

open RustCrypto.BigEndian

private theorem toNat_nibble (xs : Sphincs.Bytes) (hlen : xs.length = 32) (i : Nat) (hi : i < 36) :
    Sphincs.toNat xs / 2^(256-4*(i+1)) % 16 =
      (xs[i/2]'(by omega)).toNat / 2^(4-4*(i%2)) % 16 := by
  have hk : i/2 < xs.length := by omega
  let tail := xs.drop (i/2+1)
  have hadd : xs.take (i/2) ++ [xs[i/2]] ++ tail = xs := by
    rw [←List.take_succ_eq_append_getElem hk]
    exact List.take_append_drop _ _
  have hvalue := congrArg Sphincs.toNat hadd
  change Sphincs.toNat ((xs.take (i/2) ++ [xs[i/2]]) ++ tail) = _ at hvalue
  unfold Sphincs.toNat at hvalue
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at hvalue
  rw [fold_bytes] at hvalue
  have he : 256 - 4*(i+1) = 8*tail.length+(4-4*(i%2)) := by
    simp only [tail,List.length_drop,hlen]
    omega
  rw [he,Nat.pow_add,←Nat.div_div_eq_div_mul,Nat.pow_mul]
  change (Sphincs.toNat xs / 256^tail.length) / _ % 16 = _
  have hv : Sphincs.toNat xs / 256^tail.length = 256*Sphincs.toNat (xs.take (i/2)) + xs[i/2].toNat := by
    change _ = Sphincs.toNat xs at hvalue
    rw [←hvalue,Nat.mul_add_div (show 0 < 256^tail.length from Nat.pow_pos (by decide : 0 < 256)),Nat.div_eq_of_lt (toNat_lt tail),Nat.add_zero]
    rfl
  rw [hv]
  rcases (show i%2=0 ∨ i%2=1 by omega) with hr | hr <;> rw [hr] <;> norm_num <;> omega

theorem digits_eq (code : Aeneas.Std.Array U8 18#usize) (hash : Sphincs.Bytes)
    (hlen : hash.length = 32) (hcode : code.val.map (fun b => UInt8.ofBitVec b.bv) = hash.take 18) :
    (expectedDigits code).val.map UScalar.val = Implementation.digitsOfHash hash := by
  apply List.ext_getElem
  · simp [Implementation.digitsOfHash, Sphincs.chainCount]
  · intro i hi hj
    have h : i < 36 := by simpa using hi
    have hk : i/2 < code.val.length := by have := code.property; change code.val.length = 18 at this; omega
    have ht : i/2 < (hash.take 18).length := by simp [hlen]; omega
    have hm : i/2 < (code.val.map (fun b => UInt8.ofBitVec b.bv)).length := by simpa using hk
    have hb := congrArg (fun (xs : List UInt8) => xs[i/2]!) hcode
    simp only [getElem!_pos (code.val.map (fun b => UInt8.ofBitVec b.bv)) (i/2) hm,
      getElem!_pos (hash.take 18) (i/2) ht,List.getElem_map,List.getElem_take] at hb
    have hd := expected_digit code i h
    rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by simpa using h)] at hd
    simp only [Implementation.digitsOfHash,List.getElem_map,List.getElem_range]
    rw [hd,toNat_nibble hash hlen i h,digitAt,getElem?_pos code.val (i/2) hk,Option.getD_some,Nat.shiftRight_eq_div_pow,←hb]
    rfl

/-- Source decoding accepts precisely the 36-digit words whose sum is 340. -/
@[step] theorem codeword_decodeDigest (code : Aeneas.Std.Array U8 18#usize) (hash : Sphincs.Bytes)
    (hlen : hash.length = 32) (hcode : code.val.map (fun b => UInt8.ofBitVec b.bv) = hash.take 18) :
    lean_sphincs.wots.codeword code ⦃ out =>
      out.map (fun xs => xs.val.map UScalar.val) =
        if (Implementation.digitsOfHash hash).sum = Sphincs.targetSum then some (Implementation.digitsOfHash hash) else none ⦄ := by
  apply WP.spec_mono (codeword_spec code)
  intro out hout
  have hd := digits_eq code hash hlen hcode
  have hlenCode : (expectedDigits code).val.length = 36 := (expectedDigits code).property
  have hs : sumPrefix (expectedDigits code) 36 = (Implementation.digitsOfHash hash).sum := by
    rw [sumPrefix,List.take_of_length_le hlenCode.le,hd]
  rw [hout,hs]
  simp only [Sphincs.targetSum]
  split <;> simp_all

end RustCrypto.Codeword

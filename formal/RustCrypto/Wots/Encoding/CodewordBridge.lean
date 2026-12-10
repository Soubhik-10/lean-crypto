module
public import RustCrypto.Wots.Encoding.Codeword
public import Statement.LeanSphincs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Codeword

/-- The little-endian bytes of the digest passed to the production codeword decoder. -/
def digestBytes (d : Sphincs.Digest) : Aeneas.Std.Array U8 18#usize :=
  Aeneas.Std.Array.from ((HashSig.littleEndianBytes 18 d).map fun b => (⟨b.toBitVec⟩ : U8))
    (by simp [HashSig.littleEndianBytes])

theorem digit_eq (d : Sphincs.Digest) (i : Sphincs.ChainIndex) :
    digitAt (digestBytes d) i.val = (Sphincs.TargetSum.base2bDigits d i).val := by
  have hi : i.val < 72 := i.isLt
  have hin : i.val / 4 < (digestBytes d).val.length := by simp; omega
  unfold digitAt
  rw [getElem?_pos (digestBytes d).val (i.val / 4) hin]
  simp only [Option.getD_some, digestBytes,
    Aeneas.Std.Array.from_val, List.getElem_map, HashSig.littleEndianBytes,
    List.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  change (((d.extractLsb' (8 * (i.val / 4)) 8).extractLsb' (6 - 2 * (i.val % 4)) 2).toNat) =
    (d.extractLsb' (8 * (i.val / 4) + 6 - 2 * (i.val % 4)) 2).toNat
  apply congrArg BitVec.toNat
  ext k hk
  have hb : 6 - 2 * (i.val % 4) + k < 8 := by omega
  simp only [BitVec.getElem_extractLsb', BitVec.getLsbD_extractLsb', decide_eq_true hb, Bool.true_and]
  congr 1
  omega

theorem digits_eq (d : Sphincs.Digest) :
    (expectedDigits (digestBytes d)).val.map UScalar.val =
      List.ofFn (fun i => (Sphincs.TargetSum.base2bDigits d i).val) := by
  apply List.ext_getElem
  · simp [Sphincs.chainCount]
  · intro i hi hother
    have h : i < 72 := by simpa using hi
    have hv := expected_digit (digestBytes d) i h
    rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ i (by simpa using h)] at hv
    simp only [List.getElem_map, List.getElem_ofFn]
    exact hv.trans (digit_eq d ⟨i,h⟩)

/-- On every 144-bit digest, the translated Rust and beta.2 accept and return the same digits. -/
@[step] theorem codeword_decodeDigest (d : Sphincs.Digest) :
    lean_sphincs.wots.codeword (digestBytes d) ⦃ out =>
      out.map (fun xs => xs.val.map UScalar.val) =
        (Sphincs.TargetSum.decodeDigest d).map (fun xs => List.ofFn fun i => (xs i).val) ⦄ := by
  apply WP.spec_mono (codeword_spec (digestBytes d))
  intro out hout
  have hs : sumPrefix (expectedDigits (digestBytes d)) 72 =
      HashSig.digitSum (Sphincs.TargetSum.base2bDigits d) := by
    have htake : (expectedDigits (digestBytes d)).val.length ≤ 72 := by simp
    rw [sumPrefix, List.take_of_length_le htake, digits_eq, HashSig.digitSum]
  rw [hout, hs]
  simp only [Sphincs.TargetSum.decodeDigest, Sphincs.TargetSum.Valid, Sphincs.targetSum]
  by_cases h : HashSig.digitSum (Sphincs.TargetSum.base2bDigits d) = 142 <;> simp [h, digits_eq]

end RustCrypto.Codeword

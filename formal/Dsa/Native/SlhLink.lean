module

public import Dsa.Native.RustSlh
public import LeanCrypto.BigEndian

@[expose] public section
namespace Dsa.Native.SlhLink

/-- The MIR step appends the next byte and truncates to the machine word. -/
theorem step_append (x : BitVec 64) (b : BitVec 8) :
    RustSlh.indexStep x b = (x ++ b).setWidth 64 := by
  rw [BitVec.setWidth_append_eq_shiftLeft_setWidth_or]
  rfl

private theorem step_toNat (x : BitVec 64) (b : UInt8) :
    (RustSlh.indexStep x b.toBitVec).toNat = (256 * x.toNat + b.toNat) % 2^64 := by
  rw [step_append, BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add]
  simp [Nat.mul_comm]

private theorem fold_refines (xs : List UInt8) (x : BitVec 64) :
    (xs.foldl (fun a b => RustSlh.indexStep a b.toBitVec) x).toNat =
      (xs.foldl (fun a b => 256 * a + b.toNat) x.toNat) % 2^64 := by
  induction xs generalizing x with
  | nil =>
      simp only [List.foldl_nil, Nat.mod_eq_of_lt x.isLt]
  | cons b xs ih =>
      simp only [List.foldl_cons]
      rw [ih, step_toNat, LeanCrypto.BigEndian.fold_bytes, LeanCrypto.BigEndian.fold_bytes]
      conv =>
        lhs
        rw [← Nat.mod_add_mod, Nat.mul_mod_mod, Nat.mod_add_mod]

/-- The fold produces the big-endian integer modulo the register width. -/
theorem index_word (xs : List UInt8) :
    (xs.foldl (fun a b => RustSlh.indexStep a b.toBitVec) 0).toNat =
      LeanCrypto.BigEndian.decode xs % 2^64 :=
  fold_refines xs 0

/-- For a width whose Rust shift gives the low-bit mask, masking is reduction
modulo the corresponding power of two. Variant proofs check the mask width. -/
theorem mask_mod (v : BitVec 64) (bits : Nat)
    (mask : ((BitVec.allOnes 64) >>> (64 - bits)).toNat = 2^bits - 1) :
    (RustSlh.indexMask v bits).toNat = v.toNat % 2^bits := by
  rw [RustSlh.indexMask, BitVec.toNat_and, mask, Nat.and_two_pow_sub_one_eq_mod]

end Dsa.Native.SlhLink

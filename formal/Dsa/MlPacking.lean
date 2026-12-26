module

public import Dsa.RustMlWrapper

@[expose] public section
namespace Dsa.Ml.Wrapper
open Dsa.Native MlWire

def Supported (w : Nat) : Prop := w = 4 ∨ w = 6 ∨ w = 10 ∨ w = 18 ∨ w = 20

/-- Parameters extracted from both switches tile a 256-coefficient polynomial
    exactly. No partial chunk is silently discarded by chunks_exact. -/
theorem packing_shape (w : Nat) (valid : Supported w) :
    let (c,b) := shape w
    w ≤ 20 ∧ 0 < c ∧ 0 < b ∧ b ≤ 16 ∧ w*c = 8*b ∧
      (32*w / b) * c = 256 ∧ (32*w / b) * b = 32*w := by
  rcases valid with rfl | rfl | rfl | rfl | rfl <;> decide

/-- The callback indices group * COEFFICIENTS + i are precisely 0..255
    in order. Thus their products and sums also fit usize. -/
theorem callback_order (w : Nat) (valid : Supported w) :
    let (c,b) := shape w
    (List.range (32*w / b)).flatMap (fun g => (List.range c).map (fun i => g*c+i)) =
      List.range 256 := by
  have indices (n c : Nat) :
      (List.range n).flatMap (fun g => (List.range c).map (fun i => g*c+i)) =
        List.range (n*c) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.range_succ, List.flatMap_append, ih, Nat.succ_mul, List.range_add]
      simp
  dsimp only
  rw [indices]
  exact congrArg List.range (packing_shape w valid).2.2.2.2.2.1

private theorem pack_word (w : Nat) (xs : List Nat) (i : Nat) (v : BitVec 128)
    (fit : ∀ x ∈ xs, x < 2^w) (pending : v.toNat < 2^(i*w))
    (budget : i*w + w*xs.length ≤ 128) :
    (packWord w xs i v).toNat = v.toNat + 2^(i*w) * value w xs := by
  induction xs generalizing i v with
  | nil => simp [packWord, value]
  | cons x xs ih =>
    rw [List.length_cons, Nat.mul_succ] at budget
    have hx := fit x (by simp)
    have hs : x <<< (i*w) + v.toNat < 2^((i+1)*w) := by
      rw [Nat.shiftLeft_eq, Nat.mul_comm, Nat.succ_mul, Nat.pow_add]
      exact Nat.lt_of_lt_of_le (Nat.add_lt_add_left pending _)
        (by rw [← Nat.mul_succ]; exact Nat.mul_le_mul_left _ hx)
    have lim : 2^((i+1)*w) ≤ 2^128 :=
      Nat.pow_le_pow_right (by decide) (by rw [Nat.succ_mul]; omega)
    have cast : x < 2^128 :=
      Nat.lt_of_lt_of_le hx (Nat.pow_le_pow_right (by decide) (by omega))
    let u := v ||| (BitVec.ofNat 128 x <<< (i*w))
    have hu : u.toNat = x <<< (i*w) + v.toNat := by
      unfold u
      rw [BitVec.toNat_or, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat, Nat.mod_eq_of_lt cast,
        Nat.mod_eq_of_lt (show x <<< (i*w) < 2^128 by omega), Nat.or_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt pending]
    rw [packWord, ih (i+1) u (fun y hy => fit y (by simp [hy])) (by rwa [hu])
      (by rw [Nat.succ_mul]; omega), hu, Nat.shiftLeft_eq, Nat.succ_mul, Nat.pow_add, value,
      Nat.mul_add]
    ac_rfl

private theorem unpack_word (w : Nat) (v : BitVec 128) (n i : Nat) (width : w ≤ 20)
    (budget : i*w + w*n ≤ 128) :
    unpackWord w v n i = digits w n (v.toNat / 2^(i*w)) := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [Nat.mul_succ] at budget
    have mask : (1#128 <<< w).toNat = 2^w := by
      rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat]
      change (1 * 2^w) % 2^128 = 2^w
      rw [Nat.one_mul, Nat.mod_eq_of_lt (Nat.pow_lt_pow_right (by decide) (by omega))]
    have pos : 1#128 ≤ (1#128 <<< w) := by
      rw [BitVec.le_def, mask]
      exact Nat.two_pow_pos w
    have small : (v.toNat / 2^(i*w)) % 2^w < 2^31 :=
      Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos w))
        (Nat.pow_le_pow_right (by decide) (by omega))
    rw [unpackWord, digits, ih (i+1) (by rw [Nat.succ_mul]; omega),
      Nat.succ_mul, Nat.pow_add, Nat.div_div_eq_div_mul]
    congr 1
    have cast :
        (((v >>> (i*w)) &&& ((1#128 <<< w) - 1#128)).truncate 32).toNat =
          v.toNat / 2^(i*w) % 2^w := by
      rw [BitVec.truncate, BitVec.toNat_setWidth, BitVec.toNat_and, BitVec.toNat_ushiftRight,
        BitVec.toNat_sub_of_le pos, mask, Nat.shiftRight_eq_div_pow]
      change (_ &&& (2^w - 1)) % 2^32 = _
      rw [Nat.and_two_pow_sub_one_eq_mod, Nat.mod_eq_of_lt (Nat.lt_trans small (by decide : 2^31 < 2^32))]
    rw [BitVec.toInt_eq_toNat_of_lt (by rw [cast]; omega), cast, Int.toNat_natCast]

private theorem take_digits (w b n x : Nat) (h : b ≤ n) :
    (digits w n x).take b = digits w b x := by
  induction b generalizing n x with
  | zero => simp [digits]
  | succ b ih =>
    cases n with
    | zero => omega
    | succ n => simp [digits, ih n _ (by omega)]

private theorem digits_blocks (w n m x y : Nat) (h : x < 2^(w*n)) :
    digits w (n+m) (x + 2^(w*n)*y) = digits w n x ++ digits w m y := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using h
    simp [this, digits]
  | succ n ih =>
    rw [Nat.mul_succ, Nat.pow_add] at h
    rw [Nat.succ_add, Nat.mul_succ, Nat.pow_add, Nat.mul_comm _ (2^w), Nat.mul_assoc,
      digits, digits, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
    simp [ih _ ((Nat.div_lt_iff_lt_mul (Nat.two_pow_pos w)).mpr h)]

private theorem pack_chunks (w c b n : Nat) (xs : List Nat) (fits : ∀ x ∈ xs, x < 2^w)
    (len : xs.length = n*c) (bytes : b ≤ 16) (align : w*c = 8*b) :
    packChunks w c b n xs = digits 8 (n*b) (value w xs) := by
  induction n generalizing xs with
  | zero => simp [packChunks, digits]
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have sz : (xs.take c).length = c := by rw [List.length_take]; omega
    have ok : ∀ x ∈ xs.take c, x < 2^w := fun x h => fits x (List.mem_of_mem_take h)
    have low := value_lt _ _ ok
    rw [sz, align] at low
    have val := value_append w (xs.take c) (xs.drop c)
    rw [List.take_append_drop, sz, align] at val
    rw [packChunks, take_digits _ _ _ _ bytes, pack_word _ _ _ _ ok (by simp)
      (by rw [sz,align]; omega), ih _ (fun x h => fits x (List.mem_of_mem_drop h))
        (by rw [List.length_drop]; omega), Nat.succ_mul, Nat.add_comm _ b, val,
      digits_blocks _ _ _ _ _ low]
    simp

private theorem unpack_chunks (w c b n : Nat) (xs : List Nat) (fits : ∀ x ∈ xs, x < 256)
    (len : xs.length = n*b) (bytes : b ≤ 16) (align : w*c = 8*b) (width : w ≤ 20) :
    unpackChunks w c b n xs = digits w (n*c) (value 8 xs) := by
  induction n generalizing xs with
  | zero => simp [unpackChunks, digits]
  | succ n ih =>
    rw [Nat.succ_mul] at len
    have sz : (xs.take b).length = b := by rw [List.length_take]; omega
    have low := value_lt 8 (xs.take b) (fun x h => fits x (List.mem_of_mem_take h))
    rw [sz, ← align] at low
    have lim : value 8 (xs.take b) < 2^128 :=
      Nat.lt_of_lt_of_le low (Nat.pow_le_pow_right (by decide) (by omega))
    have val := value_append 8 (xs.take b) (xs.drop b)
    rw [List.take_append_drop, sz, ← align] at val
    rw [unpackChunks, unpack_word _ _ _ _ width (by omega), BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt lim, ih _ (fun x h => fits x (List.mem_of_mem_drop h))
        (by rw [List.length_drop]; omega), Nat.succ_mul, Nat.add_comm _ c, val,
      digits_blocks _ _ _ _ _ low]
    simp

/-- Every allowed polynomial is packed in little-endian FIPS 204 order. -/
theorem pack_refines (w : Nat) (valid : Supported w) (xs : List Nat)
    (len : xs.length = 256) (fit : ∀ x ∈ xs, x < 2^w) :
    pack w xs = digits 8 (32*w) (value w xs) := by
  obtain ⟨_,_,_,bytes,align,groups,size⟩ := packing_shape w valid
  exact (pack_chunks w _ _ _ xs fit (len.trans groups.symm) bytes align).trans
    (by rw [size])

/-- This includes arbitrary attacker-supplied byte strings of the right width.
    The mask is below 2^20, so the u128-to-i32 cast preserves each value. -/
theorem unpack_refines (w : Nat) (valid : Supported w) (xs : List Nat)
    (len : xs.length = 32*w) (fit : ∀ x ∈ xs, x < 256) :
    unpack w xs = digits w 256 (value 8 xs) := by
  obtain ⟨width,_,_,bytes,align,groups,size⟩ := packing_shape w valid
  unfold unpack
  rw [len]
  exact (unpack_chunks w _ _ _ xs fit (len.trans size.symm) bytes align width).trans
    (by rw [groups])

theorem digit_bound (w n x v : Nat) (mem : v ∈ MlWire.digits w n x) :
    v < 2 ^ w := by
  induction n generalizing x with
  | zero => simp [MlWire.digits] at mem
  | succ n ih =>
    rw [MlWire.digits,List.mem_cons] at mem
    rcases mem with rfl | tail
    · exact Nat.mod_lt _ (Nat.two_pow_pos _)
    · exact ih _ tail

/-- Complete 256-coefficient round trip for the actual group operators. -/
theorem packed_polynomial (w : Nat) (valid : Supported w) (xs : List Nat)
    (len : xs.length = 256) (fit : ∀ x ∈ xs, x < 2^w) :
    (pack w xs).length = 32*w ∧ (∀ x ∈ pack w xs, x < 256) ∧ unpack w (pack w xs) = xs := by
  rw [pack_refines w valid xs len fit]
  have bound := value_lt w xs fit
  rw [len, Nat.mul_comm w 256, show 256*w = 8*(32*w) by omega] at bound
  have size := digits_length 8 (32*w) (value w xs)
  have bytes : ∀ x ∈ digits 8 (32*w) (value w xs), x < 256 :=
    fun x h => digit_bound _ _ _ _ h
  refine ⟨size, bytes, ?_⟩
  rw [unpack_refines w valid _ size bytes, value_digits,
    Nat.mod_eq_of_lt bound, ← len, digits_value _ _ fit]

end Dsa.Ml.Wrapper

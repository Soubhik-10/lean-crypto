import Ecdsa.Common
import Ecdsa.Rust
import Adapters.Sha2Compression

namespace Ecdsa.Nonce
open LeanCrypto Adapters.Sha2
set_option exponentiation.threshold 521

def width : Variant → Nat
  | .sha384 => Rust.P384.SECRET_KEY_BYTES
  | .sha512 => Rust.P521.SECRET_KEY_BYTES

def bits : Variant → Nat
  | .sha384 => Rust.P384.bits
  | .sha512 => Rust.P521.bits

def order : Variant → Nat
  | .sha384 => Rust.P384.SCALAR_ORDER
  | .sha512 => Rust.P521.SCALAR_ORDER

def container : Variant → Nat
  | .sha384 => Rust.P384.nonce.2
  | .sha512 => Rust.P521.nonce.2

def size : Variant → Nat
  | .sha384 => Rust.P384.DIGEST_BYTES
  | .sha512 => Rust.P521.DIGEST_BYTES

def hash := digest compressBlock

theorem hash_size (v : Variant) (x : Bytes) : (hash v x).length = size v := by
  rw [hash, digest_width]
  cases v <;> rfl

theorem sizes (v : Variant) :
    2^(bits v - 1) < order v ∧ order v < 2^bits v ∧ 2^bits v ≤ 256^width v ∧
    width v = (bits v + 7) / 8 ∧ width v ≤ container v ∧
    0 < size v ∧ size v ≤ width v ∧ width v ≤ 2 * size v ∧ width v ≤ 66 := by
  cases v <;> decide

/-- High-to-low limb loop when the prefix contains 528 bits. The two
    fields in each result limb are disjoint, so OR is addition. -/
def shr7 (x : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let hi := x / 2^64
           shr7 hi n * 2^64 + (2^57 * (hi % 128) ||| x % 2^64 / 128)

theorem shift_loop (x n : Nat) (fit : x < (2^64)^n) : shr7 x n = x / 128 := by
  induction n generalizing x with
  | zero => simp only [Nat.pow_zero] at fit; unfold shr7; omega
  | succ n ih =>
    rw [Nat.pow_succ] at fit
    rw [shr7, ih _ ((Nat.div_lt_iff_lt_mul (by decide)).mpr fit),
      ← Nat.two_pow_add_eq_or_of_lt (show x % 2^64 / 128 < 2^57 by omega)]
    omega

/-- RFC 6979 discards whole trailing octets first, then the excess bits. -/
def bits2int (v : Variant) (d : Bytes) :=
  let count := d.length - (8 * d.length - bits v) / 8
  BigEndian.decode (d.take count) / 2^(8 * count - bits v)

def digestScalar (v : Variant) (d : Bytes) :=
  let raw := d.take (width v)
  let x := BigEndian.decode raw
  let z := if raw.length * 8 - bits v = 0 then x else shr7 x Rust.P521.limbs
  if z < order v then z else z - order v

theorem truncation (v : Variant) (d : Bytes) :
    bits2int v d = BigEndian.decode (d.take (width v)) /
      2^((d.take (width v)).length * 8 - bits v) ∧
    (d.take (width v)).length * 8 - bits v =
      (if bits v = 521 ∧ 66 ≤ d.length then 7 else 0) := by
  have count : d.length - (8 * d.length - bits v) / 8 = min (width v) d.length := by
    cases v <;> simp only [width, bits, Rust.P384.bits, Rust.P521.bits,
      Rust.P384.SECRET_KEY_BYTES, Rust.P521.SECRET_KEY_BYTES] <;> omega
  constructor
  · unfold bits2int
    rw [count]
    dsimp only
    rw [← List.take_eq_take_min, List.length_take, Nat.mul_comm 8]
  · cases v <;> simp only [List.length_take, width, bits, Rust.P384.bits, Rust.P521.bits,
      Rust.P384.SECRET_KEY_BYTES, Rust.P521.SECRET_KEY_BYTES] <;> simp <;> (try split) <;> omega

theorem order_bound (v : Variant) : 2^bits v < 2 * order v := by cases v <;> decide

theorem digest_scalar (v : Variant) (d : Bytes) :
    digestScalar v d = bits2int v d % order v ∧ bits2int v d < 2^bits v := by
  let raw := d.take (width v)
  have bound := BigEndian.toNat_lt raw
  have small : bits2int v d < 2^bits v := by
    rw [(truncation v d).1, Nat.div_lt_iff_lt_mul (by apply Nat.two_pow_pos), ← Nat.pow_add]
    rw [show 256 = 2^8 by decide, ← Nat.pow_mul] at bound
    exact Nat.lt_of_lt_of_le bound (Nat.pow_le_pow_right (by decide) (by unfold raw; omega))
  refine ⟨?_, small⟩
  rw [← once _ _ (Nat.lt_trans small (order_bound v)), (truncation v d).1]
  unfold digestScalar
  dsimp only
  rw [(truncation v d).2]
  split
  · have fit : BigEndian.decode raw < (2^64)^Rust.P521.limbs := by
      have len : raw.length ≤ 66 := by
        simp only [raw, List.length_take]
        cases v <;> exact Nat.le_trans (Nat.min_le_left _ _) (by decide)
      exact Nat.lt_of_lt_of_le bound (Nat.le_trans (Nat.pow_le_pow_right (by decide) len) (by decide))
    rw [ite_eq_right (by decide : ¬ (7 : Nat) = 0), shift_loop _ _ fit]
  · simp

def verifyInput (v : Variant) (d : Bytes) :=
  if d.isEmpty then none else some (digestScalar v d)

theorem verify_trait (v : Variant) (d : Bytes) :
    verifyInput v d = if d = [] then none else some (bits2int v d % order v) := by
  simp [verifyInput, (digest_scalar v d).1]

theorem fixed (v : Variant) (d : Bytes) (len : d.length = size v) :
    digestScalar v d = BigEndian.decode d % order v ∧
    verifyInput v d = some (BigEndian.decode d % order v) := by
  have raw : d.take (width v) = d ∧ (d.take (width v)).length * 8 - bits v = 0 := by
    cases v
    · exact ecdsa_input .sha384 d len
    · exact ecdsa_input .sha512 d len
  have eq : bits2int v d = BigEndian.decode d := by
    rw [(truncation v d).1]
    rw [raw.2, raw.1, Nat.pow_zero, Nat.div_one]
  have ne : d ≠ [] := by
    intro h
    rw [h, List.length_nil] at len
    cases v <;> revert len <;> decide
  simp [(digest_scalar v d).1, eq, verify_trait, ne]

theorem message (v : Variant) (m : Bytes) :
    digestScalar v (hash v m) = BigEndian.decode (hash v m) % order v ∧
    verifyInput v (hash v m) = some (BigEndian.decode (hash v m) % order v) :=
  fixed v _ (hash_size v m)

end Ecdsa.Nonce

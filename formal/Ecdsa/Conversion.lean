import Ecdsa.Indexed
import Ecdsa.Prehash

namespace Ecdsa.Conversion
open LeanCrypto Adapters.Sha2 Indexed Nonce

/-- Bytes are numbered from the least significant end of the slice. -/
theorem index (i n : Nat) (hi : i < 8*n) :
    i/8 < n ∧ i%8*8 < 64 := by omega

private theorem place (i : Nat) : B^(i/8) * 2^(i%8*8) = 256^i := by
  rw [show 256 = 2^8 by decide, ← Nat.pow_mul,
    ← Nat.pow_mul, ← Nat.pow_add]
  congr 1
  omega

def put (x i : Nat) (b : UInt8) :=
  write x (i/8) (limb x (i/8) ||| 2^(i%8*8) * b.toNat)

/-- No bits at or above the next byte have been set. The OR adds a
    disjoint byte and never carries into the following limb. -/
theorem put_eq (x i : Nat) (b : UInt8) (h : x < 256^i) :
    put x i b = x + 256^i*b.toNat := by
  let k := i%8*8
  have lo : limb x (i/8) < 2^k := by
    apply Nat.lt_of_le_of_lt (Nat.mod_le _ _)
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B)), Nat.mul_comm]
    rwa [place]
  have fit : limb x (i/8) + 2^k*b.toNat < B := by
    have bound := Nat.mul_le_mul_left (2^k) (show b.toNat + 1 ≤ 256 from b.toNat_lt)
    rw [Nat.mul_succ, show 256 = 2^8 by decide, ← Nat.pow_add] at bound
    have limit : 2^(k+8) ≤ B := Nat.pow_le_pow_right (by decide) (by unfold k; omega)
    omega
  have step := write_carry x (i/8) (2^k*b.toNat)
  dsimp only at step
  rw [Nat.div_eq_of_lt fit, Nat.mod_eq_of_lt fit, Nat.mul_zero, Nat.add_zero,
    ← Nat.mul_assoc, place] at step
  rw [put, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt lo, Nat.add_comm]
  exact step

/-- Traverse the tail first, exactly the reverse enumeration of the wire bytes. -/
def read : Bytes → Nat
  | [] => 0
  | b :: rest => put (read rest) rest.length b

theorem read_eq (d : Bytes) : read d = BigEndian.decode d := by
  induction d with
  | nil => rfl
  | cons b d ih =>
    rw [read, ih, put_eq _ _ _ (BigEndian.toNat_lt _), Nat.add_comm]
    unfold BigEndian.decode
    rw [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    exact (BigEndian.fold_bytes d b.toNat).symm

def byte (x i : Nat) := (limb x (i/8) / 2^(i%8*8)).toUInt8

theorem byte_eq (x i : Nat) : byte x i = (x / 256^i).toUInt8 := by
  have dvd : 2^(i%8*8) * 256 ∣ B := by
    rw [show 256 = 2^8 by decide, ← Nat.pow_add]
    exact Nat.pow_dvd_pow 2 (by omega)
  apply UInt8.toNat_inj.mp
  change limb x (i/8) / 2^(i%8*8) % 256 = x / 256^i % 256
  rw [← Nat.mod_mul_right_div_self _ _ 256, limb, Nat.mod_mod_of_dvd _ dvd,
    Nat.mod_mul_right_div_self, Nat.div_div_eq_div_mul, place]

def emit (width x : Nat) := (List.range width).reverse.map (byte x)

theorem emit_eq (w x : Nat) : emit w x = BigEndian.encode w x := by
  simp only [emit, BigEndian.encode, funext (byte_eq x)]

theorem roundtrip (d : Bytes) : emit d.length (read d) = d := by
  rw [emit_eq, read_eq, BigEndian.bigEndian_toNat]

def diff (x y : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => diff x y i ||| (limb x i ^^^ limb y i)

private theorem xor_zero (x y : Nat) : x ^^^ y = 0 ↔ x = y := by
  constructor
  · intro h
    have h' := congrArg (· ^^^ y) h
    simpa [Nat.xor_assoc] using h'
  · rintro rfl
    simp

theorem diff_eq (x y i : Nat) :
    diff x y i = 0 ↔ x % B^i = y % B^i := by
  induction i with
  | zero => simp [diff,Nat.mod_one]
  | succ i ih =>
    rw [diff, Nat.or_eq_zero_iff, ih, xor_zero]
    constructor
    · rintro ⟨l,h⟩
      rw [low_step, low_step y, l, h]
    · intro h
      have lo := congrArg (· % B^i) h
      have hi := congrArg (· / B^i) h
      rw [Nat.pow_succ, Nat.mod_mul_right_div_self, Nat.mod_mul_right_div_self] at hi
      exact ⟨by simpa only [Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow B (Nat.le_succ i))] using lo, hi⟩

theorem predicates (x y n : Nat) (hx : x < B^n) (hy : y < B^n) :
    (diff x y n = 0 ↔ x = y) ∧ ((minus x y n).2 = 1 ↔ x < y) := by
  rw [diff_eq, Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy]
  exact ⟨Iff.rfl, (sub_words n x y hx hy).2⟩

theorem valid_eq (x q n : Nat) (hx : x < B^n) (hq : q < B^n) :
    (diff x 0 n ≠ 0 ∧ (minus x q n).2 = 1) ↔ valid q x := by
  exact and_congr (not_congr (predicates x 0 n hx (Nat.pow_pos (by decide))).1)
    (predicates _ _ _ hx hq).2

def select (x y : Nat) (pick : Bool) : Nat → Nat
  | 0 => 0
  | i+1 => select x y pick i + B^i * (if pick then limb y i else limb x i)

theorem select_eq (x y : Nat) (pick : Bool) (i : Nat) :
    select x y pick i = (if pick then y else x) % B^i := by
  induction i with
  | zero => simp [select,Nat.mod_one]
  | succ i ih =>
    rw [select, ih, low_step]
    cases pick <;> rfl

/-- reduce_once uses two u64 overflowing subtractions per word, unlike
    sub_with_borrow's single widened subtraction. -/
def sub (x y : Nat) : Nat → Nat × Nat
  | 0 => (0, 0)
  | i+1 =>
    let (z,b) := sub x y i
    let a := limb x i
    let c := limb y i
    let tmp := (B + a - c) % B
    (z + B^i * ((B + tmp - b) % B), if a < c ∨ tmp < b then 1 else 0)

private theorem borrows (a c b : Nat) (ha : a < B) (hc : c < B) (hb : b ≤ 1) :
    let tmp := (B + a - c) % B
    ((B + tmp - b) % B, if a < c ∨ tmp < b then 1 else 0) =
      ((B + a - c - b) % B, 1 - (B + a - c - b) / B) := by
  dsimp only
  unfold B at *
  split <;> apply Prod.ext <;> simp only <;> omega

theorem sub_eq (x y i : Nat) : sub x y i = minus x y i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have h := borrows _ _ _ (limb_lt x i) (limb_lt y i) (borrow_words x y i).2.2
    simpa only [sub, ih, minus] using congrArg
      (fun p => ((minus x y i).1 + B^i * p.1, p.2)) h

def reduce (n x q : Nat) :=
  let (z,b) := sub x q n
  select z x (b == 1) n

theorem reduce_eq (n x q : Nat) (hx : x < B^n) (hq : q < B^n) :
    reduce n x q = if x < q then x else x-q := by
  obtain ⟨eq,lt⟩ := sub_words n x q hx hq
  simp only [reduce, sub_eq, select_eq, beq_iff_eq, lt, eq]
  split
  · exact Nat.mod_eq_of_lt hx
  · rw [show B^n+x-q = (x-q)+B^n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (show x-q < B^n by omega), Nat.mod_eq_of_lt (by omega)]

end Ecdsa.Conversion

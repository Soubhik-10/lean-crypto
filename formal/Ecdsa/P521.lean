import Ecdsa.Der
import Ecdsa.Point
import Ecdsa.Rust
import Ecdsa.Window
import Ecdsa.Power

namespace Ecdsa.P521

open Rust Rust.P521

set_option exponentiation.threshold 521

theorem widths :
    limbs = 9 ∧ bits = 521 ∧ hashes = [512, 512] ∧ nonce = (576, 72) ∧
    DIGEST_BYTES = 64 ∧ SECRET_KEY_BYTES = 66 ∧ SECRET_KEY_BYTES + 1 = 67 ∧
    PUBLIC_KEY_BYTES = 133 ∧ SIGNATURE_BYTES = 132 ∧ 8 * DIGEST_BYTES ≤ bits ∧
    256 ^ DIGEST_BYTES < SCALAR_ORDER := by decide

theorem parameters :
    FIELD_PRIME = 2^521 - 1 ∧ 0 < SCALAR_ORDER ∧ SCALAR_ORDER < FIELD_PRIME ∧ FIELD_PRIME < 2 * SCALAR_ORDER ∧
    FIELD_PRIME < (2^64)^limbs ∧ GENERATOR_X < FIELD_PRIME ∧ GENERATOR_Y < FIELD_PRIME ∧
    (GENERATOR_Y^2 + 3*GENERATOR_X) % FIELD_PRIME =
    (GENERATOR_X^3 + CURVE_B) % FIELD_PRIME := by decide

theorem source : publicOrder = true ∧ foldWhen = true ∧ fieldMask = 511 ∧ foldRight = 9 ∧ foldLeft = 55 ∧
    hashCounts routes true = (1,0,1,0) ∧ hashCounts routes false = (1,0,0,0) := by decide

theorem inputs (len r s : Nat) :
    raw SECRET_KEY_BYTES SCALAR_ORDER len r s ↔
      len = SIGNATURE_BYTES ∧ valid SCALAR_ORDER r ∧ valid SCALAR_ORDER s := by rfl

theorem digest (e : Nat) (h : e < 256^DIGEST_BYTES) :
    (if e < SCALAR_ORDER then e else e - SCALAR_ORDER) = e % SCALAR_ORDER :=
  once _ _ (Nat.lt_trans h (by decide))

theorem projective (x r : Nat) (hx : x < FIELD_PRIME) (hr : r < SCALAR_ORDER)
    (matchX : Nat → Prop) (cancel : ∀ y, y < FIELD_PRIME → (matchX y ↔ x = y)) :
    (matchX r ∨ (r + SCALAR_ORDER < (2^64)^limbs ∧ r + SCALAR_ORDER < FIELD_PRIME ∧
      matchX (r + SCALAR_ORDER))) ↔ x % SCALAR_ORDER = r :=
  signature_x hx hr (by decide) (by decide) matchX cancel (by decide)

theorem montgomery (a b : Nat) :
    montMul SCALAR_ORDER (montInverse SCALAR_ORDER) limbs
        (montEncode SCALAR_ORDER limbs a) (montEncode SCALAR_ORDER limbs b) =
      montEncode SCALAR_ORDER limbs (a*b) :=
  mont_product _ _ _ _ _ (by decide) (by decide)

theorem high_bits (x : Nat) (h : 2^521 ≤ x) : ¬valid SCALAR_ORDER x ∧ FIELD_PRIME ≤ x := by
  have hp : FIELD_PRIME < 2^521 := by decide
  have hn : SCALAR_ORDER < FIELD_PRIME := by decide
  unfold valid
  omega

-- A canonical field element fits in the low nine bits of the last limb.
theorem mask (x : Nat) (h : x < FIELD_PRIME) :
    x / 2^512 ≤ fieldMask ∧ x / 2^520 ≤ 1 := by
  have hp : FIELD_PRIME < 2^521 := by decide
  have hm : fieldMask = 511 := by decide
  omega

-- The unaligned split keeps nine bits of limb 8 and shifts the rest
-- across word boundaries. The high result is an integer before re-slicing.
theorem split_product (lo limb hi : Nat) (hl : lo < 2^512) :
    let t := lo + 2^512 * (limb + 2^64 * hi)
    t % 2^521 = lo + 2^512 * (limb % (fieldMask+1)) ∧
    t / 2^521 = limb / 2^foldRight + 2^foldLeft * hi := by
  dsimp only [fieldMask, foldRight, foldLeft]
  omega

def foldProduct (t : Nat) :=
  let sum := t % 2^521 + t / 2^521
  if sum < FIELD_PRIME then sum else sum - FIELD_PRIME

theorem fold (t : Nat) (ht : t < FIELD_PRIME * FIELD_PRIME) :
    foldProduct t = t % FIELD_PRIME ∧ foldProduct t < FIELD_PRIME := by
  have hp : 2^521 = FIELD_PRIME + 1 := by decide
  have hm : 0 < FIELD_PRIME := by decide
  have hi : t / 2^521 < FIELD_PRIME := by
    apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 2^521)).mpr
    exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (by omega))
  have lo := Nat.mod_lt t (by decide : 0 < 2^521)
  have eq : t % 2^521 + t / 2^521 + FIELD_PRIME * (t / 2^521) = t := by
    have split := Nat.mod_add_div t (2^521)
    rw [show 2^521 * (t / 2^521) = FIELD_PRIME * (t / 2^521) + t / 2^521 by
      rw [← Nat.succ_mul, hp]] at split
    omega
  have result : foldProduct t = t % FIELD_PRIME := by
    unfold foldProduct
    dsimp only
    rw [once _ _ (by omega), ← Nat.add_mul_mod_self_left _ FIELD_PRIME (t / 2^521), eq]
  exact ⟨result, result.symm ▸ Nat.mod_lt t hm⟩

theorem product (x y : Nat) (hx : x < FIELD_PRIME) (hy : y < FIELD_PRIME) :
    foldProduct (x*y) = x*y % FIELD_PRIME :=
  (fold _ (Nat.mul_lt_mul_of_lt_of_lt hx hy)).1

theorem square_field (xs : List Nat) (h : xs.sum < FIELD_PRIME) :
    foldProduct (square xs) = xs.sum * xs.sum % FIELD_PRIME := by
  rw [square_correct, product _ _ h h]

theorem inverse (a : Nat) (prime : Indexed.Prime FIELD_PRIME) (ha : valid FIELD_PRIME a) :
    (a * (a^(FIELD_PRIME-2) % FIELD_PRIME)) % FIELD_PRIME = 1 := by
  rw [Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ, show (FIELD_PRIME-2).succ =
    FIELD_PRIME - 1 by decide, Indexed.fermat prime ha]

theorem sqrt_exponent : (FIELD_PRIME + 1) / 4 = 2^519 := by decide

def squares (x : Nat) : Nat → Nat
  | 0 => x
  | i+1 => foldProduct (squares x i * squares x i)

theorem repeated_square (x i : Nat) (hx : x < FIELD_PRIME) :
    squares x i = x^(2^i) % FIELD_PRIME := by
  induction i with
  | zero => simp [squares, Nat.mod_eq_of_lt hx]
  | succ i ih =>
    have h : squares x i < FIELD_PRIME := ih.symm ▸ Nat.mod_lt _ (by decide)
    rw [squares, product _ _ h h, ih, Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_succ,
        Nat.pow_mul, Nat.pow_two]

theorem sqrt_candidate (x : Nat) (hx : x < FIELD_PRIME) :
    squares x 519 = x^((FIELD_PRIME+1)/4) % FIELD_PRIME := by
  rw [sqrt_exponent, repeated_square _ _ hx]

-- A square root with the wrong parity is negated and checked again.
theorem parity (y bit : Nat) (hy : 0 < y) (hc : y < FIELD_PRIME)
    (hb : bit < 2) (different : y % 2 ≠ bit) : FIELD_PRIME - y < FIELD_PRIME ∧
    (FIELD_PRIME - y) % 2 = bit := by
  have odd : FIELD_PRIME % 2 = 1 := by decide
  omega

theorem public_multiplication {G : Type} (t : Window.Tables G) (a b : Nat)
    (ha : a < SCALAR_ORDER) (hb : b < SCALAR_ORDER) :
    (if publicOrder then Window.run t a b bits (bits,0) (bits,0) t.zero
     else Window.run t b a bits (bits,0) (bits,0) t.zero) = t.pair a b := by
  have lim : SCALAR_ORDER < 2^bits := by decide
  rw [source.1, ite_eq_left rfl]
  exact Window.mul_add_public _ _ _ _ (Nat.lt_trans ha lim) (Nat.lt_trans hb lim)

open Wire LeanCrypto

theorem signature_accept {read : Bytes → Option (Bytes × Bytes)} {write : Bytes → Bytes → Bytes}
    (rd : Reader read) (wr : Writer write) (packet bytes : Bytes) :
    der SECRET_KEY_BYTES SCALAR_ORDER (read packet) = some bytes ↔
      fromSlice SECRET_KEY_BYTES SCALAR_ORDER bytes = some bytes ∧
        write (bytes.take SECRET_KEY_BYTES) (bytes.drop SECRET_KEY_BYTES) = packet :=
  signature_iff rd wr _ _ (by decide) _ _

/-- Nonzero unused bits reject both a raw scalar and a SEC1 coordinate. -/
theorem unused_bits (head : UInt8) (tail : Bytes) (len : tail.length = 65) (bad : 1 < head.toNat) :
    ¬valid SCALAR_ORDER (decode (head :: tail)) ∧ FIELD_PRIME ≤ decode (head :: tail) := by
  apply high_bits
  simp only [decode, BigEndian.decode, List.foldl_cons, Nat.mul_zero, Nat.zero_add]
  rw [BigEndian.fold_bytes, len]
  have h := Nat.mul_le_mul_left (256^65) (show 2 ≤ head.toNat from bad)
  omega

end Ecdsa.P521

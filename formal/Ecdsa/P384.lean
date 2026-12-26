import Ecdsa.Der
import Ecdsa.Point
import Ecdsa.Jacobian

namespace Ecdsa.P384

open Rust Rust.P384

theorem widths :
    limbs = 6 ∧ bits = 384 ∧ hashes = [384, 384] ∧ nonce = (384, 48) ∧
    DIGEST_BYTES = 48 ∧ SECRET_KEY_BYTES = 48 ∧ SECRET_KEY_BYTES + 1 = 49 ∧
    PUBLIC_KEY_BYTES = 97 ∧ SIGNATURE_BYTES = 96 ∧ 8 * DIGEST_BYTES ≤ bits ∧
    256 ^ DIGEST_BYTES < 2 * SCALAR_ORDER := by decide

theorem parameters :
    0 < SCALAR_ORDER ∧ SCALAR_ORDER < FIELD_PRIME ∧ FIELD_PRIME < 2 * SCALAR_ORDER ∧
    FIELD_PRIME < (2^64)^limbs ∧ GENERATOR_X < FIELD_PRIME ∧ GENERATOR_Y < FIELD_PRIME ∧
    (GENERATOR_Y^2 + 3*GENERATOR_X) % FIELD_PRIME =
    (GENERATOR_X^3 + CURVE_B) % FIELD_PRIME := by decide

theorem source : carryWords = 1 ∧ borrowXor = 1 ∧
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

theorem inverse :
    (montInverse FIELD_PRIME * FIELD_PRIME + 1) % 2^64 = 0 ∧
    (montInverse SCALAR_ORDER * SCALAR_ORDER + 1) % 2^64 = 0 := by decide

theorem montgomery (a b m : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER) :
    montMul m (montInverse m) limbs (montEncode m limbs a) (montEncode m limbs b) =
      montEncode m limbs (a*b) := by
  rcases hm with h | h
  · subst m
    exact mont_product _ _ _ _ _ (by decide) inverse.1
  · subst m
    exact mont_product _ _ _ _ _ (by decide) inverse.2

open Wire LeanCrypto

theorem signature_accept {read : Bytes → Option (Bytes × Bytes)} {write : Bytes → Bytes → Bytes}
    (rd : Reader read) (wr : Writer write) (packet bytes : Bytes) :
    der SECRET_KEY_BYTES SCALAR_ORDER (read packet) = some bytes ↔
      fromSlice SECRET_KEY_BYTES SCALAR_ORDER bytes = some bytes ∧
        write (bytes.take SECRET_KEY_BYTES) (bytes.drop SECRET_KEY_BYTES) = packet :=
  signature_iff rd wr _ _ (by decide) _ _

end Ecdsa.P384

import Ecdsa.Power
import Ecdsa.Rust

namespace Ecdsa.P384
open Indexed Rust Rust.P384

theorem moduli (m : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER) :
    Modulus limbs m := by
  rcases hm with rfl | rfl <;> constructor <;> decide

/-- Both additions and the indexed product cover canonical operands.
    Conversion into Montgomery form separately permits any six-limb input. -/
theorem arithmetic (m a b : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER)
    (ha : a < m) (hb : b < m) :
    add limbs m a b = (a+b) % m ∧ sub limbs m a b = (a+m-b) % m ∧
    mul limbs m a b = montMul m (montInverse m) limbs a b ∧
    reduce limbs m (squareBuffer limbs a) = montMul m (montInverse m) limbs a a ∧
    mul limbs m (montEncode m limbs a) (montEncode m limbs b) = montEncode m limbs (a*b) := by
  have h := moduli m hm
  have fit := Nat.lt_trans ha h.fits
  exact ⟨add_eq h _ _ (by omega), sub_eq h _ _ ha hb, mul_eq h fit hb, square_eq h ha,
    (conversions h a fit).2.2 b⟩

theorem convert (m a : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER) (ha : a < B^limbs) :
    mul limbs m a (shiftConstant limbs m (limbs*128)) = montEncode m limbs a ∧
    mul limbs m (montEncode m limbs a) 1 = a % m :=
  let h := conversions (moduli m hm) a ha
  ⟨h.1, h.2.1⟩

set_option exponentiation.threshold 384 in
/-- Both exponents have top bit 383 and at least one lower set bit. -/
theorem inversion_digits (m : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER) :
    inverseSub = 2 ∧ 2^383 < m - inverseSub ∧ m - inverseSub < 2^384 ∧
    (digits limbs (m-inverseSub) 95).foldl (fun z d => z*16+d)
      (window limbs (m-inverseSub) (95*4) 4) = m-2 := by
  have source : inverseSub = 2 := by decide
  rw [source, schedule limbs (m-2) 95 (by decide) (by rcases hm with rfl|rfl <;> decide)]
  rcases hm with rfl|rfl <;> decide

theorem invert (m a : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER)
    (prime : Prime m) (ha : valid m a) :
    mul limbs m (montEncode m limbs a) (powPublic limbs m a (m-inverseSub) 95) =
      montEncode m limbs 1 := by
  rw [(inversion_digits m hm).1]
  exact mont_inverse (moduli m hm) prime a 95 ha (by decide) (by rcases hm with rfl|rfl <;> decide)

end Ecdsa.P384

import Ecdsa.P521
import Ecdsa.Power

namespace Ecdsa.P521
open Indexed Rust Rust.P521

set_option exponentiation.threshold 521

def lowWords (t : Nat) :=
  t % B^8 + B^8*(limb t 8 % (fieldMask+1))

def highWord (t i : Nat) :=
  limb t (i+8) / 2^foldRight ||| (2^foldLeft * limb t (i+9)) % B

def highWords (t : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => highWords t i + B^i * highWord t i

theorem low_eq (t : Nat) : lowWords t = t % 2^521 := by
  have split := Nat.mod_add_div t (B^8)
  unfold lowWords limb fieldMask B at *
  omega

theorem high_word (t i : Nat) : highWord t i = limb (t / 2^521) i := by
  have same : t / 2^521 / B^i = t / B^(i+8) / 512 := by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, Nat.pow_add, Nat.mul_assoc,
      Nat.mul_comm (2^521)]
    rfl
  have lo := limb_lt t (i+8)
  have small : limb t (i+8) / 512 < 2^55 := by unfold B at lo; omega
  have pack : (2^55 * limb t (i+9)) % B = 2^55 * (limb t (i+9) % 512) := by
    unfold B
    omega
  change highWord t i = t / 2^521 / B^i % B
  rw [highWord, same, split t (i+8), split t (i+8+1), show i+8+1 = i+9 by omega]
  unfold foldRight foldLeft
  rw [pack, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt small]
  unfold B at *
  omega

theorem high_eq (t i : Nat) : highWords t i = (t / 2^521) % B^i := by
  induction i with
  | zero => simp [highWords, Nat.mod_one]
  | succ i ih => rw [highWords, ih, high_word, low_step]

def fieldReduce (t : Nat) := add limbs FIELD_PRIME (lowWords t) (highWords t limbs)

theorem field_fold (t : Nat) (ht : t < FIELD_PRIME*FIELD_PRIME) :
    fieldReduce t = t % FIELD_PRIME ∧ fieldReduce t / 2^512 ≤ fieldMask := by
  have top : t / 2^521 < FIELD_PRIME := by
    rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 2^521)]
    exact Nat.lt_of_lt_of_le ht (Nat.mul_le_mul_left _ (by decide))
  have bottom := Nat.mod_lt t (by decide : 0 < 2^521)
  have fit : FIELD_PRIME < B^limbs := by decide
  have h : Modulus limbs FIELD_PRIME := ⟨by decide, fit, by decide⟩
  have small : t % 2^521 + t / 2^521 < 2*FIELD_PRIME := by
    have p : FIELD_PRIME + 1 = 2^521 := by decide
    omega
  have eq : fieldReduce t = foldProduct t := by
    rw [fieldReduce, low_eq, high_eq, Nat.mod_eq_of_lt (Nat.lt_trans top fit), add_eq h _ _ small,
      foldProduct, once _ _ small]
  rw [eq]
  exact ⟨(fold t ht).1, (mask _ (fold t ht).2).1⟩

/-- Rust's only special reduction path is selected by the Mersenne
    flag. The field uses canonical residues and the order uses REDC. -/
def dispatch (flag : Bool) (m t : Nat) :=
  if flag == foldWhen then fieldReduce t else reduce limbs m t

def fieldMul (a b : Nat) :=
  dispatch true FIELD_PRIME (rows false limbs a b limbs)

theorem field_mul (a b : Nat) (ha : a < FIELD_PRIME) (hb : b < FIELD_PRIME) :
    fieldMul a b = a*b % FIELD_PRIME := by
  have fit : FIELD_PRIME < B^limbs := by decide
  rw [fieldMul, Indexed.product _ _ _ (Nat.lt_trans ha fit) (Nat.lt_trans hb fit),
    dispatch, ite_eq_left (by decide)]
  exact (field_fold _ (Nat.mul_lt_mul_of_lt_of_lt ha hb)).1

theorem field_square (a : Nat) (ha : a < FIELD_PRIME) :
    dispatch true FIELD_PRIME (squareBuffer limbs a) = foldProduct (a*a) := by
  have fit : FIELD_PRIME < B^limbs := by decide
  rw [square_buffer _ _ (Nat.lt_trans ha fit), dispatch, ite_eq_left (by decide),
    (field_fold _ (Nat.mul_lt_mul_of_lt_of_lt ha ha)).1, product _ _ ha ha]

theorem field_convert (x : Nat) (hx : x < B^limbs) :
    add limbs FIELD_PRIME (lowWords x) (limb x 8 / 512) = x % FIELD_PRIME := by
  have fit : B^limbs ≤ FIELD_PRIME*FIELD_PRIME := by decide
  have hi : limb x 8 / 512 = highWords x limbs := by
    rw [high_eq, Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx),
      limb, Nat.mod_eq_of_lt (show x / B^8 < B by
        rw [Nat.div_lt_iff_lt_mul (by decide)]
        exact hx), Nat.div_div_eq_div_mul]
    rfl
  rw [hi]
  exact (field_fold x (Nat.lt_of_lt_of_le hx fit)).1

theorem scalar_modulus : Modulus limbs SCALAR_ORDER := by constructor <;> decide

theorem scalar_mul (x y : Nat) (hx : x < B^limbs) (hy : y < SCALAR_ORDER) :
    dispatch false SCALAR_ORDER (rows false limbs x y limbs) =
      montMul SCALAR_ORDER (montInverse SCALAR_ORDER) limbs x y := by
  rw [dispatch, ite_eq_right (by decide)]
  exact mul_eq scalar_modulus hx hy

theorem scalar_convert (a : Nat) (ha : a < B^limbs) :
    mul limbs SCALAR_ORDER a (shiftConstant limbs SCALAR_ORDER (limbs*128)) =
      montEncode SCALAR_ORDER limbs a ∧
    mul limbs SCALAR_ORDER (montEncode SCALAR_ORDER limbs a) 1 = a % SCALAR_ORDER :=
  let h := conversions scalar_modulus a ha
  ⟨h.1,h.2.1⟩

def fieldTable (a : Nat) : Nat → Nat
  | 0 => 1
  | d+1 => fieldMul (fieldTable a d) a

theorem table (a d : Nat) (ha : a < FIELD_PRIME) :
    fieldTable a d = a^d % FIELD_PRIME := by
  induction d with
  | zero => rw [fieldTable, Nat.pow_zero, Nat.mod_eq_of_lt (by decide)]
  | succ d ih =>
    rw [fieldTable, ih, field_mul _ _ (Nat.mod_lt _ (by decide)) ha, Nat.mod_mul_mod,
      Nat.pow_succ]

def fieldStep (a x d : Nat) :=
  let y := squares x 4
  if d = 0 then y else fieldMul y (fieldTable a d)

theorem field_power (a k : Nat) (ds : List Nat) (ha : a < FIELD_PRIME) :
    ds.foldl (fieldStep a) (a^k % FIELD_PRIME) =
      a^(ds.foldl (fun z d => z*16+d) k) % FIELD_PRIME := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    apply congrArg (fun v => ds.foldl (fieldStep a) v)
    have step : squares (a^k % FIELD_PRIME) 4 = a^(k*16) % FIELD_PRIME := by
      rw [repeated_square _ _ (Nat.mod_lt _ (by decide)), Nat.pow_mul, ← Nat.pow_mod (a^k)]
    rw [fieldStep, step]
    split
    · next h => simp [h]
    · rw [table _ _ ha, field_mul _ _ (Nat.mod_lt _ (by decide)) (Nat.mod_lt _ (by decide)),
        Nat.mod_mul_mod, Nat.mul_mod_mod, Nat.pow_add]

theorem digits_521 (m : Nat) (hm : m = FIELD_PRIME ∨ m = SCALAR_ORDER) :
    inverseSub = 2 ∧ 2^520 < m-inverseSub ∧ m-inverseSub < 2^521 ∧
    (digits limbs (m-inverseSub) 130).foldl (fun z d => z*16+d)
      (window limbs (m-inverseSub) (130*4) 4) = m-2 := by
  rw [show inverseSub = 2 by decide,
    schedule limbs (m-2) 130 (by decide) (by rcases hm with rfl|rfl <;> decide)]
  rcases hm with rfl|rfl <;> decide

theorem field_inverse (a : Nat) (prime : Prime FIELD_PRIME) (ha : valid FIELD_PRIME a) :
    let e := FIELD_PRIME-inverseSub
    let top := fieldTable a (window limbs e (130*4) 4)
    a * ((digits limbs e 130).foldl (fieldStep a) top) % FIELD_PRIME = 1 := by
  dsimp only
  rw [table _ _ ha.2, field_power _ _ _ ha.2, (digits_521 _ (Or.inl rfl)).2.2.2]
  exact inverse a prime ha

theorem scalar_inverse (a : Nat) (prime : Prime SCALAR_ORDER) (ha : valid SCALAR_ORDER a) :
    mul limbs SCALAR_ORDER (montEncode SCALAR_ORDER limbs a)
      (powPublic limbs SCALAR_ORDER a (SCALAR_ORDER-inverseSub) 130) =
      montEncode SCALAR_ORDER limbs 1 := by
  rw [(digits_521 _ (Or.inr rfl)).1]
  exact mont_inverse scalar_modulus prime a 130 ha (by decide) (by decide)

end Ecdsa.P521

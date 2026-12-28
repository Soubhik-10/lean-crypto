import Ecdsa.Indexed

namespace Ecdsa.Indexed

/-- After cancellation at i, scan the entire suffix [i+n, 2*n+1). -/
def corrected (n m t : Nat) : Nat → Nat
  | 0 => t
  | i+1 =>
    let z := corrected n m t i
    let f := (limb z i * montInverse m) % B
    let row := scan i f m z 0 n
    (scan (i+n) 0 0 row.1 row.2 (2*n+1-(i+n))).1

structure Modulus (n m : Nat) : Prop where
  large : 1 < m
  fits : m < B^n
  inverse : (montInverse m * m + 1) % B = 0

variable {n m : Nat} (h : Modulus n m)
include h

theorem propagation (t i : Nat) (ht : t < B^n*m) (hi : i ≤ n) :
    corrected n m t i = montAcc m (montInverse m) i t * B^i := by
  induction i with
  | zero => simp [corrected, montAcc]
  | succ i ih =>
    let u := montAcc m (montInverse m) i t
    let f := montFactor (montInverse m) u
    have factor : (limb (corrected n m t i) i * montInverse m) % B = f := by
      rw [limb, ih (by omega), Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < B))]
      rfl
    have row := scan_eq i f m (corrected n m t i) 0 n
    simp only [Nat.mod_eq_of_lt h.fits, Nat.add_zero] at row
    let z := scan i f m (corrected n m t i) 0 n
    have tail := scan_eq (i+n) 0 0 z.1 z.2 (2*n+1-(i+n))
    simp only [show i+n+(2*n+1-(i+n)) = 2*n+1 by omega, Nat.zero_mul, Nat.zero_add] at tail
    have full := tail.trans row
    rw [ih (by omega), Nat.mul_comm (B^i), ← Nat.add_mul] at full
    have next : montAcc m (montInverse m) (i+1) t * B^(i+1) = (u + f*m)*B^i := by
      rw [Nat.pow_succ', ← Nat.mul_assoc, montAcc,
        Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mont_cancel _ _ _ h.inverse))]
    have fit := mont_buffer m (montInverse m) n t (i+1) h.inverse h.fits ht hi
    rw [next] at fit
    rw [corrected, factor, next]
    exact exact_sum _ _ _ _ full fit

def reduce (n m t : Nat) :=
  let z := corrected n m t n
  finish (B^n) m (z / B^n % B^n) (limb z (2*n))

theorem reduce_eq (t : Nat) (ht : t < B^n*m) :
    reduce n m t = montAcc m (montInverse m) n t % m := by
  let z := corrected n m t n
  have fit : z < B^(2*n+1) := by
    rw [show z = _ from propagation h _ _ ht (Nat.le_refl _)]
    exact mont_buffer _ _ _ _ _ h.inverse h.fits ht (Nat.le_refl _)
  have top : limb z (2*n) = z / B^n / B^n := by
    have small : z / B^(2*n) < B := by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B)), ← Nat.pow_succ']
      exact fit
    rw [limb, Nat.mod_eq_of_lt small, Nat.two_mul, Nat.pow_add, Nat.div_div_eq_div_mul]
  rw [reduce, top]
  unfold z
  rw [propagation h _ _ ht (Nat.le_refl _),
    Nat.mul_div_cancel _ (Nat.pow_pos (by decide : 0 < B))]
  exact mont_finish _ _ _ _ (by have := h.large; omega) h.fits h.inverse ht

def mul (n m a b : Nat) := reduce n m (rows false n a b n)

theorem mul_eq {a b : Nat} (ha : a < B^n) (hb : b < m) :
    mul n m a b = montMul m (montInverse m) n a b := by
  rw [mul, product n a b ha (Nat.lt_trans hb h.fits),
    reduce_eq h _ (Nat.mul_lt_mul_of_lt_of_lt ha hb)]
  rfl

theorem square_eq {a : Nat} (ha : a < m) :
    reduce n m (squareBuffer n a) = montMul m (montInverse m) n a a := by
  have fit := Nat.lt_trans ha h.fits
  rw [square_buffer _ _ fit, reduce_eq h _ (Nat.mul_lt_mul_of_lt_of_lt fit ha)]
  rfl

def add (n m x y : Nat) := finish (B^n) m ((x+y) % B^n) ((x+y) / B^n)

theorem add_eq (x y : Nat) (bound : x+y < 2*m) : add n m x y = (x+y) % m := by
  have eq : (x+y) / B^n * B^n + (x+y) % B^n = x+y := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  rw [add, finish_correct h.fits (by rw [eq]; exact bound), eq]

def sub (n m x y : Nat) :=
  let d := (B^n+x-y) % B^n
  if x < y then (d+m) % B^n else d

theorem sub_eq (x y : Nat) (hx : x < m) (hy : y < m) : sub n m x y = (x+m-y) % m := by
  have := h.fits
  simp only [sub]
  split
  · rw [Nat.mod_eq_of_lt (by omega : B^n+x-y < B^n),
      show B^n+x-y+m = x+m-y+B^n by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x+m-y < B^n), Nat.mod_eq_of_lt (by omega)]
  · rw [show B^n+x-y = x-y+B^n by omega, Nat.add_mod_right,
      show x+m-y = x-y+m by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega : x-y < B^n), Nat.mod_eq_of_lt (by omega)]

def shiftFrom (n m a : Nat) : Nat → Nat
  | 0 => a
  | j+1 => let x := shiftFrom n m a j; add n m x x

theorem shift_from (a : Nat) (ha : a < m) (j : Nat) : shiftFrom n m a j = a*2^j % m := by
  induction j with
  | zero => rw [shiftFrom, Nat.pow_zero, Nat.mul_one, Nat.mod_eq_of_lt ha]
  | succ j ih =>
    have b := Nat.mod_lt (a*2^j) (Nat.lt_trans (by decide) h.large)
    rw [shiftFrom, ih, add_eq h _ _ (by omega), Nat.mod_add_mod, Nat.add_mod_mod,
      Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_two]

abbrev shiftConstant (n m : Nat) := shiftFrom n m 1

theorem shift_eq (j : Nat) : shiftConstant n m j = 2^j % m := by
  simpa only [Nat.one_mul] using shift_from h 1 h.large j

theorem conversions (a : Nat) (ha : a < B^n) :
    mul n m a (shiftConstant n m (n*128)) = montEncode m n a ∧
    mul n m (montEncode m n a) 1 = a % m ∧
    ∀ b, mul n m (montEncode m n a) (montEncode m n b) = montEncode m n (a*b) := by
  have enc (x : Nat) : montEncode m n x < m := Nat.mod_lt _ (Nat.lt_trans (by decide) h.large)
  have rep : 2^(n*128) = B^n * B^n := by
    unfold B
    rw [← Nat.pow_add, ← Nat.pow_mul, show n*128 = 64*(n+n) by omega]
  rw [shift_eq h, rep, mul_eq h ha (Nat.mod_lt _ (Nat.lt_trans (by decide) h.large)),
    mul_eq h (Nat.lt_trans (enc a) h.fits) h.large]
  refine ⟨mont_to _ _ _ _ h.large h.inverse, mont_from _ _ _ _ h.large h.inverse, ?_⟩
  intro b
  rw [mul_eq h (Nat.lt_trans (enc a) h.fits) (enc b), mont_product _ _ _ _ _ h.large h.inverse]

end Ecdsa.Indexed

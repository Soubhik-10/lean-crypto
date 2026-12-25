import Std

namespace Ecdsa

/-- The six wrapping updates in Modulus::new, followed by negation. -/
def montInverse (m : Nat) : Nat :=
  let word := m.toUInt64
  let x := (List.range 6).foldl (fun x _ => x * (2 - word * x)) (1 : UInt64)
  (-x).toNat

/-- The low product limb times the precomputed negative inverse, wrapping at 64 bits. -/
def montFactor (inv t : Nat) := (t % 2^64 * inv) % 2^64

theorem mont_cancel (m inv t : Nat) (h : (inv * m + 1) % 2^64 = 0) :
    (t + montFactor inv t * m) % 2^64 = 0 := by
  unfold montFactor
  rw [← Nat.add_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc, Nat.mod_mul_mod, Nat.add_mod_mod,
    Nat.add_comm, ← Nat.mul_succ, ← Nat.mul_mod_mod, h, Nat.mul_zero, Nat.zero_mod]

/-- Logical accumulator after each low word is cancelled. Division drops
only that word. Higher words, including the extra carry limb, are retained. -/
def montAcc (m inv : Nat) : Nat → Nat → Nat
  | 0, t => t
  | i + 1, t =>
    let u := montAcc m inv i t
    (u + montFactor inv u * m) / 2^64

/-- The correction q uses at most i words after i iterations. -/
theorem mont_invariant (m inv limbs t : Nat) (h : (inv * m + 1) % 2^64 = 0) :
    ∃ q, q < (2^64)^limbs ∧ montAcc m inv limbs t * (2^64)^limbs = t + q * m := by
  induction limbs with
  | zero => exact ⟨0, by simp [montAcc]⟩
  | succ i ih =>
    obtain ⟨q, bound, invariant⟩ := ih
    let u := montAcc m inv i t
    let f := montFactor inv u
    have step : montAcc m inv (i+1) t * 2^64 = u + f * m :=
      Nat.div_mul_cancel (Nat.dvd_of_mod_eq_zero (mont_cancel m inv u h))
    refine ⟨q + f * (2^64)^i, ?_, ?_⟩
    · have hf : f < 2^64 := Nat.mod_lt _ (by decide)
      have upper := Nat.mul_le_mul_right ((2^64)^i) (show f + 1 ≤ 2^64 from hf)
      rw [Nat.succ_mul, ← Nat.pow_succ'] at upper
      omega
    · rw [Nat.pow_succ', ← Nat.mul_assoc, step, Nat.add_mul, Nat.mul_right_comm f,
        Nat.add_mul q, ← Nat.add_assoc]
      exact congrArg (· + f * (2^64)^i * m) invariant

theorem mont_radix_unit (m inv limbs : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    ((2^64)^limbs * ((inv * m + 1) / 2^64)^limbs) % m = 1 := by
  rw [← Nat.mul_pow, Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero h), Nat.pow_mod,
    Nat.add_comm, Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hm, Nat.one_pow, Nat.mod_eq_of_lt hm]

def montMul (m inv limbs a b : Nat) := montAcc m inv limbs (a * b) % m

theorem mont_mul (m inv limbs a b : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montMul m inv limbs a b = (a * b * ((inv * m + 1) / 2^64)^limbs) % m := by
  obtain ⟨q, _, eq⟩ := mont_invariant m inv limbs (a*b) h
  let u := montAcc m inv limbs (a*b)
  let r := (2^64)^limbs
  let ri := ((inv * m + 1) / 2^64)^limbs
  calc
    _ = u * (r * ri % m) % m := by
      rw [show r * ri % m = 1 from mont_radix_unit m inv limbs hm h, Nat.mul_one]
      rfl
    _ = (a * b + q * m) * ri % m := by rw [Nat.mul_mod_mod, ← Nat.mul_assoc, ← eq]
    _ = _ := by rw [Nat.add_mul, Nat.mul_right_comm q, Nat.add_mul_mod_self_right]

/-- The corrected full product fits the 2*N+1 physical limbs at every
iteration. This also covers conversion of one unreduced N-limb input. -/
theorem mont_buffer (m inv limbs t i : Nat) (h : (inv * m + 1) % 2^64 = 0)
    (hm : m < (2^64)^limbs) (ht : t < (2^64)^limbs * m) (hi : i ≤ limbs) :
    montAcc m inv i t * (2^64)^i < (2^64)^(2 * limbs + 1) := by
  obtain ⟨q, b, eq⟩ := mont_invariant m inv i t h
  have hq : q ≤ (2^64)^limbs :=
    Nat.le_trans (Nat.le_of_lt b) (Nat.pow_le_pow_right (by decide) hi)
  have h1 := Nat.mul_le_mul hq (Nat.le_of_lt hm)
  have h2 := Nat.mul_le_mul_left ((2^64)^limbs) (Nat.le_of_lt hm)
  rw [eq, Nat.pow_succ, Nat.two_mul, Nat.pow_add]
  omega

def montEncode (m limbs a : Nat) := a * (2^64)^limbs % m

theorem mont_strip (m inv limbs a b : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montMul m inv limbs a (montEncode m limbs b) = a * b % m := by
  rw [mont_mul _ _ _ _ _ hm h, montEncode, ← Nat.mod_mul_mod,
    Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.mul_assoc a b, Nat.mul_assoc (a*b),
    ← Nat.mul_mod_mod (a*b), mont_radix_unit m inv limbs hm h, Nat.mul_one]

theorem mont_to (m inv limbs a : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montMul m inv limbs a (((2^64)^limbs * (2^64)^limbs) % m) = montEncode m limbs a :=
  mont_strip m inv limbs a ((2^64)^limbs) hm h

theorem mont_from (m inv limbs a : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montMul m inv limbs (montEncode m limbs a) 1 = a % m := by
  rw [show montMul m inv limbs (montEncode m limbs a) 1 =
        montMul m inv limbs 1 (montEncode m limbs a) by simp [montMul],
    mont_strip _ _ _ _ _ hm h, Nat.one_mul]

theorem mont_product (m inv limbs a b : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montMul m inv limbs (montEncode m limbs a) (montEncode m limbs b) =
      montEncode m limbs (a * b) := by
  rw [mont_strip _ _ _ _ _ hm h, montEncode, montEncode, Nat.mod_mul_mod, Nat.mul_right_comm]

/-- The public power table for one base, followed by four squares per digit. -/
def montTable (m inv limbs base : Nat) : Nat → Nat
  | 0 => montEncode m limbs 1
  | d+1 => montMul m inv limbs (montTable m inv limbs base d) (montEncode m limbs base)

theorem mont_table (m inv limbs a d : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montTable m inv limbs a d = montEncode m limbs (a^d) := by
  induction d with
  | zero => simp [montTable]
  | succ d ih => rw [montTable, ih, mont_product _ _ _ _ _ hm h, Nat.pow_succ]

def montSquares (m inv limbs x : Nat) : Nat → Nat
  | 0 => x
  | i+1 =>
    let y := montSquares m inv limbs x i
    montMul m inv limbs y y

theorem mont_squares (m inv limbs a i : Nat) (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    montSquares m inv limbs (montEncode m limbs a) i = montEncode m limbs (a^(2^i)) := by
  induction i with
  | zero => simp [montSquares]
  | succ i ih =>
    simp only [montSquares, ih, mont_product _ _ _ _ _ hm h]
    rw [Nat.pow_succ 2, Nat.pow_mul, Nat.pow_two]

def montWindow (m inv limbs a x d : Nat) :=
  let y := montSquares m inv limbs x 4
  if d = 0 then y else montMul m inv limbs y (montTable m inv limbs a d)

theorem mont_power (m inv limbs a k : Nat) (ds : List Nat)
    (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0) :
    ds.foldl (montWindow m inv limbs a) (montEncode m limbs (a^k)) =
      montEncode m limbs (a^(ds.foldl (fun z d => z*16+d) k)) := by
  induction ds generalizing k with
  | nil => rfl
  | cons d ds ih =>
    rw [List.foldl_cons, List.foldl_cons, ← ih]
    apply congrArg (fun x => ds.foldl (montWindow m inv limbs a) x)
    simp only [montWindow, mont_squares _ _ _ _ _ hm h, mont_table _ _ _ _ _ hm h,
      mont_product _ _ _ _ _ hm h, Nat.pow_add, Nat.pow_mul]
    split
    · next hd => simp [hd]
    · rfl

/-- Inversion for a nonzero input assumes its Fermat identity. The public
exponent is supplied as the high digit and the remaining high-to-low nibbles. -/
theorem mont_inverse (m inv limbs a top : Nat) (digits : List Nat)
    (hm : 1 < m) (h : (inv * m + 1) % 2^64 = 0)
    (exponent : digits.foldl (fun z d => z*16+d) top = m-2)
    (fermat : a^(m-1) % m = 1) :
    montMul m inv limbs (montEncode m limbs a)
      (digits.foldl (montWindow m inv limbs a) (montTable m inv limbs a top)) =
        montEncode m limbs 1 := by
  rw [mont_table _ _ _ _ _ hm h, mont_power _ _ _ _ _ _ hm h, exponent,
    mont_product _ _ _ _ _ hm h, Nat.mul_comm a, ← Nat.pow_succ,
    show (m-2).succ = m-1 by omega, montEncode, ← Nat.mod_mul_mod, fermat]
  rfl

end Ecdsa

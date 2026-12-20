module

public import Lean

@[expose] public section
namespace Dsa.Ml.Arithmetic

def q : Nat := 8380417

/-- Rust's sign-mask normalization applied to the low word. -/
def canonical (x : BitVec 32) : BitVec 32 :=
  x + (x.sshiftRight 31 &&& BitVec.ofNat 32 q)

private theorem diff_mask (x y : BitVec 32) (hx : x.toNat < 2 ^ 31) (hy : y.toNat < 2 ^ 31) :
    (x - y).sshiftRight 31 =
      if x < y then BitVec.allOnes 32 else 0#32 := by
  by_cases h : x < y
  · rw [ite_eq_left h]
    apply BitVec.eq_of_toNat_eq
    have hn := BitVec.toNat_sub_of_lt h
    have hm : (x - y).msb = true :=
      BitVec.msb_eq_true_iff_two_mul_ge.2 (by rw [hn]; simp only [BitVec.lt_def] at h; omega)
    rw [BitVec.toNat_sshiftRight_of_msb_true hm, hn, BitVec.toNat_allOnes, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.lt_def] at h
    omega
  · rw [ite_eq_right h]
    apply BitVec.eq_of_toNat_eq
    have hle : y ≤ x := Nat.le_of_not_gt h
    have hn := BitVec.toNat_sub_of_le hle
    have hm : (x - y).msb = false :=
      BitVec.msb_eq_false_iff_two_mul_lt.2 (by rw [hn]; omega)
    rw [BitVec.toNat_sshiftRight_of_msb_false hm, hn, Nat.shiftRight_eq_div_pow]
    simp only [BitVec.toNat_zero]
    omega

/-- On an input below 2q, subtracting q and normalizing gives one reduction. -/
theorem canonical_reduce (x : BitVec 32) (h : x.toNat < 2 * q) :
    canonical (x - BitVec.ofNat 32 q) = if x < BitVec.ofNat 32 q then x else x - BitVec.ofNat 32 q := by
  have hx : x.toNat < 2 ^ 31 := by unfold q at h; omega
  unfold canonical
  rw [diff_mask _ _ hx (by decide)]
  split
  · simp only [BitVec.allOnes_and, BitVec.sub_add_cancel]
  · simp only [BitVec.zero_and, BitVec.add_zero]

theorem reduced_nat (x : Nat) (hx : x < 2 * q) :
    (canonical (BitVec.ofNat 32 x - BitVec.ofNat 32 q)).toNat = x % q := by
  have xb : x < 2 ^ 32 := by unfold q at hx; omega
  have h : (BitVec.ofNat 32 x).toNat < 2 * q := by simpa [Nat.mod_eq_of_lt xb] using hx
  rw [canonical_reduce _ h]
  have hx' : (BitVec.ofNat 32 x).toNat = x := Nat.mod_eq_of_lt xb
  have hq : (BitVec.ofNat 32 q).toNat = q := rfl
  split
  · rename_i hs
    have hs' : x < q := by simpa only [BitVec.lt_def, hx', hq] using hs
    rw [hx', Nat.mod_eq_of_lt hs']
  · rename_i hs
    have qs : BitVec.ofNat 32 q ≤ BitVec.ofNat 32 x := by
      simp only [BitVec.lt_def, hx', hq] at hs
      simpa only [BitVec.le_def, hx', hq] using Nat.le_of_not_gt hs
    simp only [BitVec.toNat_sub_of_le qs, hx', hq]
    have hqs : q ≤ x := by simpa only [BitVec.le_def, hx', hq] using qs
    unfold q at *
    omega

/-- A floor reciprocal loses at most one in the quotient.
The start of the scale interval is positive, and the first factor is below the scale. -/
private theorem reciprocal_bounds (x a s d : Nat) (hs : x < s) (hd : 0 < d) :
    let quotient := x * (a * s / d) / s
    quotient * d ≤ x * a ∧ x * a < (quotient + 2) * d := by
  dsimp only
  let c := a * s / d
  let k := x * c / s
  let r := a * s % d
  have hc : c * d + r = a * s := Nat.div_add_mod' _ _
  have hr : r < d := Nat.mod_lt _ hd
  have hk : k * s + x * c % s = x * c := Nat.div_add_mod' _ _
  have hklo : k * s ≤ x * c := by omega
  have hkhi : x * c < (k + 1) * s := by
    rw [Nat.add_mul, Nat.one_mul]
    have := Nat.mod_lt (x * c) (by omega : 0 < s)
    omega
  have mul_c : x * c * d + x * r = x * a * s := by
    rw [Nat.mul_assoc x c d, ← Nat.mul_add, hc, Nat.mul_assoc]
  have mul_k : k * d * s ≤ x * c * d := by
    rw [Nat.mul_right_comm k d s]
    exact Nat.mul_le_mul_right _ hklo
  have upper : x * c * d < (k + 1) * d * s := by
    rw [Nat.mul_right_comm (k + 1) d s]
    exact Nat.mul_lt_mul_of_pos_right hkhi hd
  have error : x * r < d * s := by
    rw [Nat.mul_comm d s]
    exact Nat.mul_lt_mul_of_lt_of_le hs (Nat.le_of_lt hr) hd
  change k * d ≤ x * a ∧ x * a < (k + 2) * d
  constructor
  · apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < s)
    omega
  · have h : x * a * s < (k + 2) * d * s := by
      rw [show k + 2 = (k + 1) + 1 by omega, Nat.add_mul, Nat.one_mul, Nat.add_mul]
      omega
    exact Nat.lt_of_mul_lt_mul_right h

def center (x : BitVec 32) : BitVec 32 :=
  x - (~~~((x - BitVec.ofNat 32 (q / 2 + 1)).sshiftRight 31) &&& BitVec.ofNat 32 q)

def addMod (a b : BitVec 32) : BitVec 32 :=
  canonical (a + b - BitVec.ofNat 32 q)

/-- The actual sign-mask expression is congruent and centered. -/
theorem center_correct (x : BitVec 32) (hx : x.toNat < q) :
    (center x).toInt = (if x.toNat ≤ q / 2 then (x.toNat : Int) else (x.toNat : Int) - q) := by
  have hsmall : x.toNat < 2 ^ 31 := by unfold q at hx; omega
  have h : center x = (if x < 4190209#32 then x else x - 8380417#32) := by
    unfold center
    rw [diff_mask _ _ hsmall (by decide)]
    change x - (~~~(ite (x < 4190209#32) (BitVec.allOnes 32) 0#32) &&& 8380417#32) = _
    split
    · simp only [BitVec.not_allOnes, BitVec.zero_and, BitVec.sub_zero]
    · simp only [BitVec.not_zero, BitVec.allOnes_and]
  rw [h]
  have hi : (2 * x.toNat < 2^32) := by unfold q at hx; omega
  simp only [BitVec.lt_def, BitVec.toNat_ofNat]
  change (if x.toNat < 4190209 then x else x - 8380417#32).toInt = _
  by_cases b : x.toNat < 4190209
  · rw [ite_eq_left b, ite_eq_left (by unfold q; omega), BitVec.toInt_eq_toNat_of_lt hi]
  · rw [ite_eq_right b, ite_eq_right (by unfold q; omega)]
    simp only [BitVec.toInt_sub, BitVec.toInt_eq_toNat_of_lt hi, show (8380417#32 : BitVec 32).toInt = 8380417 by decide,
      q]
    apply Int.bmod_eq_of_le <;> omega

theorem addMod_correct (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (addMod a b).toNat = (a.toNat + b.toNat) % q := by
  have hsum : a.toNat + b.toNat < 2 * q := by omega
  have hw : a.toNat + b.toNat < 2 ^ 32 := by unfold q at hsum; omega
  have hs : a + b = BitVec.ofNat 32 (a.toNat + b.toNat) := by
    apply BitVec.eq_of_toNat_eq
    simp only [BitVec.toNat_add, BitVec.toNat_ofNat]
  simp only [addMod, hs, reduced_nat _ hsum]

/-- The 64-bit target starts with the full 46-bit product, then uses a
128-bit reciprocal multiplication. The last casts are the Rust narrowing casts. -/
def mulMod64 (a b : BitVec 32) : BitVec 32 :=
  let product := a.signExtend 64 * b.signExtend 64
  let quot := ((product.setWidth 128 * BitVec.ofNat 128 (2 ^ 46 / q)) >>> 46).setWidth 64
  canonical ((product - quot * BitVec.ofNat 64 q).setWidth 32 - BitVec.ofNat 32 q)

private theorem product_bound (a b : Nat) (ha : a < q) (hb : b < q) :
    a * b < 2 ^ 46 := by
  have le := Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)
  have bound : q * q < 2 ^ 46 := by decide
  omega

private theorem residue_remaining (x k d : Nat) (lo : k * d ≤ x) :
    (x - k * d) % d = x % d := by
  calc _ = (x - k * d + k * d) % d := (Nat.add_mul_mod_self_right ..).symm
       _ = x % d := by rw [Nat.sub_add_cancel lo]



private theorem shr_narrow_of_lt {w v : Nat} (bits : BitVec w) (shift : Nat)
    (h : bits.toNat / 2 ^ shift < 2 ^ v) :
    ((bits >>> shift).setWidth v).toNat = bits.toNat / 2 ^ shift := by
  simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt h]

private theorem quotient64_nat (p : BitVec 64) (hp : p.toNat < 2 ^ 46) :
    (((p.setWidth 128 * BitVec.ofNat 128 (2 ^ 46 / q)) >>> 46).setWidth 64).toNat =
      p.toNat * (2 ^ 46 / q) / 2 ^ 46 := by
  let coeff := 2 ^ 46 / q
  let p128 := p.setWidth 128
  let c128 := BitVec.ofNat 128 coeff
  have pNat : p128.toNat = p.toNat := BitVec.toNat_setWidth_of_le (by decide : 64 ≤ 128)
  have cNat : c128.toNat = coeff := by
    apply Nat.mod_eq_of_lt
    decide
  have prodMax := Nat.mul_le_mul_right coeff (Nat.le_of_lt hp)
  have kmax : (2 ^ 46 : Nat) * coeff < 2 ^ 70 := by decide
  have prod70 := Nat.lt_of_le_of_lt prodMax kmax
  have prodBound : p128.toNat * c128.toNat < 2 ^ 128 := by
    rw [pNat, cNat]
    exact Nat.lt_trans prod70 (by decide : (2 ^ 70 : Nat) < 2 ^ 128)
  have prodNat : (p128 * c128).toNat = p.toNat * coeff := by
    rw [BitVec.toNat_mul_of_lt prodBound, pNat, cNat]
  have divSmall : (p128 * c128).toNat / 2 ^ 46 < 2 ^ 64 := by
    rw [prodNat]
    exact Nat.div_lt_of_lt_mul (Nat.lt_trans prod70 (by decide : (2 ^ 70 : Nat) < 2 ^ 64 * 2 ^ 46))
  change (((p128 * c128) >>> 46).setWidth 64).toNat = _
  rw [shr_narrow_of_lt _ _ divSmall, prodNat]


private theorem redWord (p k : BitVec 64)
    (h1 : k.toNat * q ≤ p.toNat) (h2 : p.toNat < (k.toNat + 2) * q) :
    (canonical ((p - k * BitVec.ofNat 64 q).setWidth 32 - BitVec.ofNat 32 q)).toNat =
    p.toNat % q := by
  let qm := BitVec.ofNat 64 q
  have hm : qm.toNat = q := rfl
  have h64 : k.toNat * q < 2 ^ 64 := Nat.lt_of_le_of_lt h1 p.isLt
  have mulNat : (k * qm).toNat = k.toNat * q :=
    BitVec.toNat_mul_of_lt (by rw [hm]; exact h64) |>.trans (by rw [hm])
  have edge : k * qm ≤ p := by
    rw [BitVec.le_def, mulNat]
    exact h1
  have subNat : (p - k * qm).toNat = p.toNat - k.toNat * q :=
    (BitVec.toNat_sub_of_le edge).trans (by rw [mulNat])
  have subWord : (p - k * qm).setWidth 32 = BitVec.ofNat 32 (p.toNat - k.toNat * q) :=
    congrArg (BitVec.ofNat 32) subNat
  have h2' : p.toNat < k.toNat * q + 2 * q := by simpa only [Nat.add_mul] using h2
  have hrem : p.toNat - k.toNat * q < 2 * q := (Nat.sub_lt_iff_lt_add' h1).2 h2'
  change (canonical ((p - k * qm).setWidth 32 - BitVec.ofNat 32 q)).toNat = _
  rw [subWord]
  exact (reduced_nat _ hrem).trans (residue_remaining _ _ _ h1)

theorem mulMod64_correct (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (mulMod64 a b).toNat = (a.toNat * b.toNat) % q := by
  let p := a.signExtend 64 * b.signExtend 64
  let k := ((p.setWidth 128 * BitVec.ofNat 128 (2 ^ 46 / q)) >>> 46).setWidth 64
  have p46 := product_bound _ _ ha hb
  have prodNat : p.toNat = a.toNat * b.toNat := by
    have am : a.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 (by unfold q at ha; omega)
    have bm : b.msb = false := BitVec.msb_eq_false_iff_two_mul_lt.2 (by unfold q at hb; omega)
    dsimp only [p]
    simp only [BitVec.signExtend_eq_setWidth_of_msb_false am, BitVec.signExtend_eq_setWidth_of_msb_false bm, BitVec.toNat_mul, BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64)]
    apply Nat.mod_eq_of_lt
    omega
  have hp : p.toNat < 2 ^ 46 := by rw [prodNat]; exact p46
  have hk : k.toNat = p.toNat * (2 ^ 46 / q) / 2 ^ 46 := quotient64_nat p hp
  have bounds : k.toNat * q ≤ p.toNat ∧ p.toNat < (k.toNat + 2) * q := by
    rw [hk]
    simpa only [Nat.one_mul, Nat.mul_one] using reciprocal_bounds p.toNat 1 (2 ^ 46) q hp (by decide)
  have hm := redWord p k bounds.1 bounds.2
  rw [prodNat] at hm
  exact hm

/-- Quotient correction as implemented with the signed 32-bit mask. -/
def correctDivision (k r m : BitVec 32) : BitVec 32 × BitVec 32 :=
  let mask := ~~~((r - m).sshiftRight 31)
  (k + (mask &&& 1#32), r - (mask &&& m))

private theorem correctDivision_eq (k r m : BitVec 32) (hr : r < 16777216#32)
    (hm : m < 16777216#32) :
    correctDivision k r m = if r < m then (k, r) else (k + 1#32, r - m) := by
  unfold correctDivision
  have hr' : r.toNat < 2 ^ 31 := by change r.toNat < 2 ^ 24 at hr; omega
  have hm' : m.toNat < 2 ^ 31 := by change m.toNat < 2 ^ 24 at hm; omega
  rw [diff_mask _ _ hr' hm']
  split
  · simp only [BitVec.not_allOnes, BitVec.zero_and, BitVec.add_zero, BitVec.sub_zero]
  · simp only [BitVec.not_zero, BitVec.allOnes_and]

/-- The word computation uses the result of the short multipliers. -/
def divRem (modulus : Nat) (x : BitVec 32) : BitVec 32 × BitVec 32 :=
  let m := BitVec.ofNat 32 modulus
  let k := (x * BitVec.ofNat 32 (2 ^ 24 / modulus)) >>> 24
  let r := x - k * m
  correctDivision k r m

/-- Both parameter sets use the same exact division algorithm for the full
accepted input interval of the Rust helper. -/
private theorem divRem_correct (modulus : Nat) (x : BitVec 32)
    (hx : x.toNat < 2 ^ 24) (hm : modulus = 190464 ∨ modulus = 523776) :
    (divRem modulus x).1.toNat = x.toNat / modulus ∧
    (divRem modulus x).2.toNat = x.toNat % modulus := by
  let estimate := x.toNat * (2 ^ 24 / modulus) / 2 ^ 24
  have range := reciprocal_bounds x.toNat 1 (2 ^ 24) modulus hx (by rcases hm with h | h <;> omega)
  simp only [Nat.one_mul, Nat.mul_one] at range
  have md : 0 < modulus := by rcases hm with h | h <;> omega
  have h1 : estimate * modulus ≤ x.toNat := range.1
  have h2 : x.toNat < (estimate + 2) * modulus := range.2
  have hb1 : x.toNat * (2 ^ 24 / modulus) < 2 ^ 32 := by rcases hm with h | h <;> rw [h] <;> omega
  have hb2 : estimate * modulus < 2 ^ 32 := by omega
  have hb3 : estimate + 1 < 2 ^ 32 := by
    dsimp only [estimate]
    omega
  have hd32 : modulus < 2 ^ 32 := by rcases hm with h | h <;> omega
  have hd24 : modulus < 2 ^ 24 := by rcases hm with h | h <;> omega
  have hdRecip : 2 ^ 24 / modulus < 2 ^ 32 := by
    have := Nat.div_le_self (2 ^ 24) modulus
    omega
  have hn : x.toNat - estimate * modulus < 2 ^ 24 := by omega
  let k := (x * BitVec.ofNat 32 (2 ^ 24 / modulus)) >>> 24
  let m := BitVec.ofNat 32 modulus
  let r := x - k * m
  have km : k.toNat = estimate := by
    simp only [k, estimate, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, BitVec.toNat_mul,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt hdRecip, Nat.mod_eq_of_lt hb1]
  have mm : m.toNat = modulus := Nat.mod_eq_of_lt hd32
  have kmul : (k * m).toNat = estimate * modulus := by
    simp only [BitVec.toNat_mul, km, mm, Nat.mod_eq_of_lt hb2]
  have hm' : m < 16777216#32 := by
    rw [BitVec.lt_def, mm]
    exact hd24
  have rm : r.toNat = x.toNat - estimate * modulus := by
    dsimp only [r]
    have hkm : k * m ≤ x := by simpa only [BitVec.le_def, kmul] using h1
    simp only [BitVec.toNat_sub_of_le hkm, kmul]
  have hr : r < 16777216#32 := by
    rw [BitVec.lt_def, rm]
    exact hn
  have heq : divRem modulus x = correctDivision k r m := rfl
  rw [heq, correctDivision_eq k r m hr hm']
  by_cases small : r < m
  · rw [ite_eq_left small]
    simp only [BitVec.lt_def, rm, mm] at small
    simp only [km, rm]
    have h : x.toNat / modulus = estimate ∧ x.toNat % modulus = x.toNat - estimate * modulus :=
      (Nat.div_mod_unique md).2 ⟨by rw [Nat.mul_comm modulus estimate]; omega, small⟩
    exact ⟨h.1.symm, h.2.symm⟩
  · rw [ite_eq_right small]
    have large : m ≤ r := Nat.le_of_not_gt small
    simp only [BitVec.toNat_sub_of_le large, BitVec.toNat_add, km, rm, mm]
    have hl : modulus ≤ x.toNat - estimate * modulus := by simpa only [BitVec.le_def, rm, mm] using large
    change (estimate + 1) % 2 ^ 32 = _ ∧ _
    rw [Nat.mod_eq_of_lt hb3]
    have h : x.toNat / modulus = estimate + 1 ∧
        x.toNat % modulus = x.toNat - estimate * modulus - modulus :=
      (Nat.div_mod_unique md).2 ⟨by rw [Nat.mul_comm modulus, Nat.add_mul, Nat.one_mul]; omega,
        by rw [Nat.add_mul, Nat.two_mul] at h2; omega⟩
    exact ⟨h.1.symm, h.2.symm⟩

theorem divRem44 (x : BitVec 32) (hx : x.toNat < 2 ^ 24) :
    (divRem 190464 x).1.toNat = x.toNat / 190464 ∧
    (divRem 190464 x).2.toNat = x.toNat % 190464 :=
  divRem_correct 190464 x hx (Or.inl rfl)

theorem divRem65 (x : BitVec 32) (hx : x.toNat < 2 ^ 24) :
    (divRem 523776 x).1.toNat = x.toNat / 523776 ∧
    (divRem 523776 x).2.toNat = x.toNat % 523776 :=
  divRem_correct 523776 x hx (Or.inr rfl)

/-- The three folds of the non-64-bit target's reducer. The split multiplier
provides the already assembled exact product as the input. -/
def fold (x : BitVec 64) : BitVec 64 :=
  let high := x >>> 23
  (x &&& BitVec.ofNat 64 (2 ^ 23 - 1)) + (high <<< 13) - high

private theorem fold_value (x : BitVec 64) (hx : x.toNat < 2 ^ 46) :
    (fold x).toNat = x.toNat % 2 ^ 23 + x.toNat / 2 ^ 23 * 8191 := by
  let hi := x >>> 23
  let lo := x &&& BitVec.ofNat 64 (2 ^ 23 - 1)
  have hh : hi.toNat = x.toNat / 2 ^ 23 := by
    dsimp only [hi]
    rw [BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  have hl : lo.toNat = x.toNat % 2 ^ 23 := by
    dsimp only [lo]
    rw [BitVec.toNat_and]
    change x.toNat &&& (2 ^ 23 - 1) = _
    rw [Nat.and_two_pow_sub_one_eq_mod]
  have sh : (hi <<< 13).toNat = hi.toNat * 2 ^ 13 := by
    rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq]
    apply Nat.mod_eq_of_lt
    rw [hh]
    omega
  have hAdd : (lo + (hi <<< 13)).toNat = lo.toNat + (hi <<< 13).toNat := by
    apply BitVec.toNat_add_of_lt
    rw [hl, sh, hh]
    omega
  have hSub : hi ≤ lo + (hi <<< 13) := by
    rw [BitVec.le_def, hAdd, sh]
    omega
  change (lo + (hi <<< 13) - hi).toNat = _
  rw [BitVec.toNat_sub_of_le hSub, hAdd, sh, hl, hh]
  omega

private theorem fold_preserves (x : BitVec 64) (hx : x.toNat < 2 ^ 46) :
    (fold x).toNat % q = x.toNat % q := by
  rw [fold_value x hx]
  have hSum : x.toNat % 2 ^ 23 + x.toNat / 2 ^ 23 * 8191 + x.toNat / 2 ^ 23 * q = x.toNat := by
    have := Nat.div_add_mod' x.toNat (2 ^ 23)
    unfold q
    omega
  calc _ = (x.toNat % 2 ^ 23 + x.toNat / 2 ^ 23 * 8191 + x.toNat / 2 ^ 23 * q) % q :=
         (Nat.add_mul_mod_self_right ..).symm
       _ = x.toNat % q := by rw [hSum]

/-- The exact 64-bit shifts and masks reduce any product below 2^46
without changing the residue modulo q. Three passes suffice before narrowing. -/
theorem reduceFold_correct (x : BitVec 64) (h : x.toNat < 2 ^ 46) :
    let folded := fold (fold (fold x))
    (canonical (folded.setWidth 32 - BitVec.ofNat 32 q)).toNat = x.toNat % q := by
  have h1 : (fold x).toNat < 2 ^ 36 := by rw [fold_value x h]; omega
  have b1 : (fold x).toNat < 2 ^ 46 := by omega
  have h2 : (fold (fold x)).toNat < 2 ^ 27 := by rw [fold_value _ b1]; omega
  have b2 : (fold (fold x)).toNat < 2 ^ 46 := by omega
  have h3 : (fold (fold (fold x))).toNat < 2 * q := by
    rw [fold_value _ b2]
    unfold q
    omega
  dsimp only
  rw [show (fold (fold (fold x))).setWidth 32 = BitVec.ofNat 32 (fold (fold (fold x))).toNat by
    rfl]
  rw [reduced_nat _ h3, fold_preserves _ b2, fold_preserves _ b1, fold_preserves _ h]

end Dsa.Ml.Arithmetic

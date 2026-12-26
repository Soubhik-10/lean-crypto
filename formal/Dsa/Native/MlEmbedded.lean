module

public import Dsa.Native.MlLink

@[expose] public section
namespace Dsa.Native.MlEmbedded

open Dsa.Ml.Arithmetic

def step (a b : BitVec 32) (i : Nat) : BitVec 32 :=
  (b <<< i) &&& (0#32 - ((a >>> i) &&& 1#32))

def partialSum (a b : BitVec 32) : Nat → BitVec 32
  | 0 => 0
  | i + 1 => partialSum a b i + step a b i

private theorem digit (a i : Nat) :
    a % 2^(i+1) = a % 2^i + 2^i * (a / 2^i % 2) := by
  rw [Nat.pow_succ, ← Nat.mod_mul_right_div_self, ← Nat.mod_mul_right_mod a (2^i) 2]
  exact (Nat.mod_add_div _ _).symm

/-- The shift can discard high bits when the mask is zero. When selected,
the entire term fits in the product bound, including for 24-bit dividends. -/
theorem prefix_value (a b : BitVec 32) (h : a.toNat * b.toNat < 2^32) (n : Nat) :
    (partialSum a b n).toNat = a.toNat % 2^n * b.toNat := by
  induction n with
  | zero => simp [partialSum, Nat.mod_one]
  | succ i ih =>
    have lim := Nat.lt_of_le_of_lt
      (Nat.mul_le_mul_right b.toNat (Nat.mod_le a.toNat (2^(i+1)))) h
    rw [digit, Nat.add_mul] at lim ⊢
    have bit : ((a >>> i) &&& 1#32).toNat = a.toNat / 2^i % 2 := by
      rw [BitVec.toNat_and, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
      exact Nat.and_two_pow_sub_one_eq_mod _ 1
    have term : (step a b i).toNat = 2^i * (a.toNat / 2^i % 2) * b.toNat := by
      unfold step
      by_cases e : a.toNat / 2^i % 2 = 0
      · have hz : ((a >>> i) &&& 1#32) = 0#32 := BitVec.eq_of_toNat_eq (bit.trans e)
        simp [hz, e]
      · have one : a.toNat / 2^i % 2 = 1 := by omega
        have ho : ((a >>> i) &&& 1#32) = 1#32 := BitVec.eq_of_toNat_eq (bit.trans one)
        rw [ho, show 0#32 - 1#32 = BitVec.allOnes 32 by decide, BitVec.and_allOnes,
            BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, Nat.mul_comm, one, Nat.mul_one]
        rw [one, Nat.mul_one] at lim
        exact Nat.mod_eq_of_lt (by omega)
    rw [partialSum, BitVec.toNat_add, ih, term, Nat.mod_eq_of_lt lim]

def short (soft : Bool) (a b : BitVec 32) : BitVec 32 :=
  if soft then partialSum a b 12 else a * b

theorem short_value (soft : Bool) (a b : BitVec 32) (ha : a.toNat < 4096)
    (hp : a.toNat * b.toNat < 2^32) :
    (short soft a b).toNat = a.toNat * b.toNat := by
  cases soft
  · exact BitVec.toNat_mul_of_lt hp
  · exact (prefix_value a b hp 12).trans (by rw [Nat.mod_eq_of_lt ha])

def lo (a : BitVec 32) := a &&& 4095#32
def hi (a : BitVec 32) := a >>> 12

def assemble (soft : Bool) (a b : BitVec 32) : BitVec 64 :=
  let low := short soft (lo a) (lo b)
  let mid := short soft (lo a) (hi b) + short soft (hi a) (lo b)
  let high := short soft (hi a) (hi b)
  low.setWidth 64 + (mid.setWidth 64 <<< 12) + (high.setWidth 64 <<< 24)

private theorem split_word (a : BitVec 32) (ha : a.toNat < q) :
    (lo a).toNat < 4096 ∧ (hi a).toNat < 4096 ∧
    (lo a).toNat + (hi a).toNat * 4096 = a.toNat := by
  have hl : (lo a).toNat = a.toNat % 4096 := by
    rw [lo, BitVec.toNat_and]
    exact Nat.and_two_pow_sub_one_eq_mod _ 12
  rw [hl, hi, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
  unfold q at ha
  omega

private theorem small {x y : Nat} (hx : x < 4096) (hy : y < 4096) : x*y < 2^24 :=
  show x*y < 4096*4096 from Nat.mul_lt_mul_of_lt_of_le hx (Nat.le_of_lt hy) (by decide)

theorem assemble_value (soft : Bool) (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (assemble soft a b).toNat = a.toNat * b.toNat := by
  obtain ⟨al, ah, ae⟩ := split_word a ha
  obtain ⟨bl, bh, be⟩ := split_word b hb
  have ll := small al bl
  have lh := small al bh
  have hl := small ah bl
  have hh := small ah bh
  unfold assemble
  simp only [BitVec.toNat_add, BitVec.toNat_shiftLeft, Nat.shiftLeft_eq,
    BitVec.toNat_setWidth_of_le (by decide : 32 ≤ 64),
    short_value soft _ _ al (Nat.lt_trans ll (by decide : 2^24 < 2^32)),
    short_value soft _ _ al (Nat.lt_trans lh (by decide : 2^24 < 2^32)),
    short_value soft _ _ ah (Nat.lt_trans hl (by decide : 2^24 < 2^32)),
    short_value soft _ _ ah (Nat.lt_trans hh (by decide : 2^24 < 2^32))]
  rw [← ae, ← be, Nat.add_mul, Nat.mul_add, Nat.mul_add,
    ← Nat.mul_assoc, Nat.mul_right_comm _ 4096, Nat.mul_right_comm _ 4096,
    ← Nat.mul_assoc _ _ 4096]
  omega

def mulMod (soft : Bool) (a b : BitVec 32) :=
  let x := assemble soft a b
  canonical ((fold (fold (fold x))).setWidth 32 - BitVec.ofNat 32 q)

theorem polynomial_product (soft : Bool) (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    mulMod soft a b = RustMl.mulMod64 a b := by
  have eq := assemble_value soft a b ha hb
  have bound : (assemble soft a b).toNat < 2^46 := by
    rw [eq]
    exact Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt ha) (Nat.le_of_lt hb)) (by decide)
  apply BitVec.eq_of_toNat_eq
  exact (reduceFold_correct _ bound).trans (by rw [eq, MlLink.mul_correct _ _ ha hb])

/-- Twiddle::multiply on narrow targets calls mul_mod with the twiddle first. -/
theorem twiddle (soft : Bool) (z x : BitVec 32) (hz : z.toNat < q) (hx : x.toNat < q) :
    (mulMod soft z x).toNat = z.toNat * x.toNat % q := by
  rw [polynomial_product soft z x hz hx, MlLink.mul_correct _ _ hz hx]

def divide (soft : Bool) (m : Nat) (x : BitVec 32) :=
  let k := short soft (BitVec.ofNat 32 (2^24 / m)) x >>> 24
  let d := BitVec.ofNat 32 m
  correctDivision k (x - short soft k d) d

private theorem short_eq (s : Bool) (a b : BitVec 32) (ha : a.toNat < 4096)
    (hp : a.toNat * b.toNat < 2^32) : short s a b = a * b :=
  BitVec.eq_of_toNat_eq ((short_value s a b ha hp).trans (BitVec.toNat_mul_of_lt hp).symm)

theorem division (s : Bool) (m : Nat) (hm : m = 190464 ∨ m = 523776)
    (x : BitVec 32) (hx : x.toNat < 2^24) : divide s m x = RustMl.divRem m x := by
  let c := BitVec.ofNat 32 (2^24 / m)
  have hc : c.toNat ≤ 88 := by rcases hm with rfl | rfl <;> decide
  have hp : c.toNat * x.toNat < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul hc (Nat.le_of_lt hx)) (by decide)
  let k := (c * x) >>> 24
  have hk : k.toNat < 256 := by
    rw [show k = (c * x) >>> 24 from rfl, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow]
    have := (c * x).isLt
    omega
  have hd : (BitVec.ofNat 32 m).toNat ≤ 523776 := by rcases hm with rfl | rfl <;> decide
  have hk' : k.toNat * (BitVec.ofNat 32 m).toNat < 2^32 :=
    Nat.lt_of_le_of_lt (Nat.mul_le_mul (Nat.le_of_lt hk) hd) (by decide)
  dsimp only [divide]
  rw [short_eq s c x (by omega) hp, short_eq s k _ (by omega) hk']
  rfl

theorem decompose (s : Bool) (p : MlParams) (g : p.gamma2 = 95232 ∨ p.gamma2 = 261888)
    (v : Nat) (hv : v < q) :
    let x := v + p.gamma2 - 1
    let parts := divide s (2*p.gamma2) (BitVec.ofNat 32 x)
    parts.1.toNat = x / (2*p.gamma2) ∧ parts.2.toNat = x % (2*p.gamma2) := by
  let x := v + p.gamma2 - 1
  have hx : x < 2^24 := by unfold q at hv; unfold x; omega
  have xe : (BitVec.ofNat 32 x).toNat = x := Nat.mod_eq_of_lt (by omega)
  have gd : MlLink.DivisionCorrect p := g.elim (MlLink.divide44 p) (MlLink.divide65 p)
  have h := gd (BitVec.ofNat 32 x) (by omega)
  rw [xe] at h
  dsimp only
  rw [division s _ (by omega) (BitVec.ofNat 32 x) (by omega)]
  exact h

end Dsa.Native.MlEmbedded

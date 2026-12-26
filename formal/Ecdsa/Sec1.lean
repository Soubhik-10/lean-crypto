import Ecdsa.Common
import Ecdsa.Rust

namespace Ecdsa.Wire
open LeanCrypto

-- Two elementary consequences of working in a prime field. Neither the
-- existence of a square root nor a parity choice is assumed.
structure PrimeFacts (p : Nat) : Prop where
  fermat : ∀ y < p, y ^ p % p = y
  squares : ∀ u v, u < p → v < p → u^2 % p = v^2 % p → u = v ∨ u + v = p

def rhs (p b x : Nat) := (x^3 + p - (3*x) % p + b) % p

def onCurve (p b x y : Nat) : Prop := x < p ∧ y < p ∧ y^2 % p = rhs p b x

def candidate (p t : Nat) := t ^ ((p+1)/4) % p

theorem candidate_square {p : Nat} (prime : PrimeFacts p) (hp : p % 4 = 3)
    (y : Nat) (hy : y < p) :
    (candidate p (y^2 % p))^2 % p = y^2 % p := by
  unfold candidate
  rw [← Nat.pow_mod, ← Nat.pow_mul, ← Nat.pow_mod, ← Nat.pow_mul,
      show 2 * ((p+1)/4 * 2) = p+1 by omega, Nat.pow_succ, Nat.mul_mod, prime.fermat y hy,
      Nat.mod_eq_of_lt hy, Nat.pow_two]

theorem parity_guard : Rust.negateOnMismatch = true := by decide

def opposite (p y : Nat) := if y = 0 then 0 else p-y

private theorem opposite_square (p y : Nat) (h : y < p) :
    opposite p y < p ∧ (opposite p y)^2 % p = y^2 % p := by
  unfold opposite
  split
  · subst y
    exact ⟨h,rfl⟩
  · refine ⟨by omega,?_⟩
    have eq : (p-y)^2 + y*p = y^2 + (p-y)*p := by
      calc
        _ = (p-y)^2 + (p-y)*y + y^2 := by
          rw [Nat.pow_two y, Nat.add_assoc, ← Nat.add_mul, Nat.sub_add_cancel (Nat.le_of_lt h),
              Nat.mul_comm p y]
        _ = _ := by
          rw [Nat.pow_two (p-y), ← Nat.mul_add, Nat.sub_add_cancel (Nat.le_of_lt h), Nat.add_comm]
    simpa [Nat.add_mul_mod_self_right] using congrArg (· % p) eq

/-- Model the candidate and both low-bit checks in Curve::decompress on
    canonical field representatives, after the Montgomery conversions. -/
def decompress (p b x bit : Nat) : Option Nat :=
  if p ≤ x then none else
    let t := rhs p b x
    let y := candidate p t
    if y^2 % p ≠ t then none else
      if (decide (y % 2 ≠ bit)) == Rust.negateOnMismatch then
        let z := opposite p y
        if z % 2 ≠ bit then none else some z
      else some y

theorem decompress_iff {p : Nat} (prime : PrimeFacts p) (hp : p % 4 = 3)
    (b x bit y : Nat) :
    decompress p b x bit = some y ↔ onCurve p b x y ∧ y % 2 = bit := by
  have pos : 0 < p := by omega
  let c := candidate p (rhs p b x)
  have hc : c < p := Nat.mod_lt _ pos
  unfold decompress
  rw [parity_guard]
  simp only [beq_iff_eq, decide_eq_true_eq]
  change (if p ≤ x then none else if c^2 % p ≠ rhs p b x then none else
    if c % 2 ≠ bit then if opposite p c % 2 ≠ bit then none else some (opposite p c)
    else some c) = some y ↔ _
  constructor
  · intro eq
    split at eq
    · contradiction
    next hx =>
      split at eq
      · contradiction
      next sq =>
        split at eq
        · split at eq
          · contradiction
          next parity =>
            rw [← Option.some.inj eq]
            obtain ⟨h,hsq⟩ := opposite_square _ _ hc
            exact ⟨⟨by omega, h, hsq.trans (Decidable.byContradiction sq)⟩, Decidable.byContradiction parity⟩
        next parity =>
          rw [← Option.some.inj eq]
          exact ⟨⟨by omega, hc, Decidable.byContradiction sq⟩, Decidable.byContradiction parity⟩
  · rintro ⟨⟨hx,hy,sq⟩,rfl⟩
    have hc2 : c^2 % p = y^2 % p := by
      unfold c
      rw [← sq, candidate_square prime hp _ hy]
    rw [ite_eq_right (Nat.not_le.mpr hx), ite_eq_right (fun bad => bad (hc2.trans sq))]
    rcases prime.squares _ _ hc hy hc2 with equal | opp
    · simp [equal]
    · have h : c % 2 ≠ y % 2 := by omega
      have z : opposite p c = y := by unfold opposite; split <;> omega
      simp [h,z]

/-- Decode only finite points, returning the canonical affine coordinates.
    The retained projective representation uses Z = one in the field. -/
def fromSec1 (w p b : Nat) : Bytes → Option (Nat × Nat)
  | [] => none
  | tag :: xs =>
    if tag = 4 ∧ xs.length = 2*w then
      let x := decode (xs.take w)
      let y := decode (xs.drop w)
      if x < p ∧ y < p ∧ y^2 % p = rhs p b x then some (x,y) else none
    else if (tag = 2 ∨ tag = 3) ∧ xs.length = w then
      let x := decode xs
      (decompress p b x (tag.toNat % 2)).map (x,·)
    else none

def toSec1 (w x y : Nat) (compressed : Bool) : Bytes :=
  if compressed then (2 + y % 2).toUInt8 :: encode x w else 4 :: (encode x w ++ encode y w)

theorem sec1_head {p : Nat} (prime : PrimeFacts p) (hp : p % 4 = 3)
    (w b x y : Nat) (tag : UInt8) (xs : Bytes) :
    fromSec1 w p b (tag :: xs) = some (x,y) ↔ onCurve p b x y ∧
      ((tag = 4 ∧ xs.length = 2*w ∧ decode (xs.take w) = x ∧ decode (xs.drop w) = y) ∨
       ((tag = 2 ∨ tag = 3) ∧ xs.length = w ∧ decode xs = x ∧ y % 2 = tag.toNat % 2)) := by
  rw [fromSec1]
  by_cases full : tag = 4 ∧ xs.length = 2*w
  · rw [ite_eq_left full]
    obtain ⟨rfl,hlen⟩ := full
    simp [hlen, onCurve]
    grind
  rw [ite_eq_right full]
  by_cases short : (tag = 2 ∨ tag = 3) ∧ xs.length = w
  · rw [ite_eq_left short]
    simp only [Option.map_eq_some_iff, Prod.mk.injEq, decompress_iff prime hp]
    grind
  rw [ite_eq_right short]
  grind

private theorem tag_value (y : Nat) :
    ((2+y%2).toUInt8 = 2 ∨ (2+y%2).toUInt8 = 3) ∧
    y%2 = (2+y%2).toUInt8.toNat % 2 := by
  rcases (show y%2 = 0 ∨ y%2 = 1 by omega) with h | h <;> rw [h] <;> decide

theorem sec1_roundtrip {p : Nat} (prime : PrimeFacts p) (hp : p % 4 = 3)
    (w : Nat) (fit : p ≤ 256^w) (b x y : Nat) (on : onCurve p b x y) (compressed : Bool) :
    fromSec1 w p b (toSec1 w x y compressed) = some (x,y) := by
  obtain ⟨lx,dx⟩ := codec w x (Nat.lt_of_lt_of_le on.1 fit)
  obtain ⟨ly,dy⟩ := codec w y (Nat.lt_of_lt_of_le on.2.1 fit)
  cases compressed
  · have take := List.take_left (l₁ := encode x w) (l₂ := encode y w)
    have drop := List.drop_left (l₁ := encode x w) (l₂ := encode y w)
    rw [lx] at take drop
    exact (sec1_head prime hp _ _ _ _ _ _).mpr ⟨on,.inl ⟨rfl, by simp [lx,ly,Nat.two_mul],
      by rw [take,dx],by rw [drop,dy]⟩⟩
  · exact (sec1_head prime hp _ _ _ _ _ _).mpr
      ⟨on,.inr ⟨(tag_value y).1,lx,dx,(tag_value y).2⟩⟩

theorem sec1_iff {p : Nat} (prime : PrimeFacts p) (hp : p % 4 = 3)
    (w : Nat) (fit : p ≤ 256^w) (b x y : Nat) (bytes : Bytes) :
    fromSec1 w p b bytes = some (x,y) ↔
      onCurve p b x y ∧ ∃ compressed, bytes = toSec1 w x y compressed := by
  constructor
  · intro h
    cases bytes with
    | nil => contradiction
    | cons tag xs =>
      obtain ⟨on,payload⟩ := (sec1_head prime hp _ _ _ _ _ _).mp h
      refine ⟨on,?_⟩
      have recover (part : Bytes) (len : part.length = w) :
          encode (decode part) w = part := len ▸ BigEndian.bigEndian_toNat part
      rcases payload with ⟨rfl,len,rfl,rfl⟩ | ⟨tagOk,len,rfl,parity⟩
      · exact ⟨false, by
          have l : (xs.take w).length = w := by simp [len]; omega
          have r : (xs.drop w).length = w := by simp [len]; omega
          simp only [toSec1, Bool.false_eq_true, ↓reduceIte, recover _ l, recover _ r,
            List.take_append_drop]⟩
      · exact ⟨true, by
          simp only [toSec1, ↓reduceIte, recover _ len, parity]
          rcases tagOk with rfl | rfl <;> rfl⟩
  · rintro ⟨on,c,rfl⟩
    exact sec1_roundtrip prime hp w fit b x y on c

end Ecdsa.Wire

namespace Ecdsa.P384
open LeanCrypto Wire Rust.P384

theorem sec1_accept (prime : PrimeFacts FIELD_PRIME) (x y : Nat) (bytes : Bytes) :
    fromSec1 SECRET_KEY_BYTES FIELD_PRIME CURVE_B bytes = some (x,y) ↔
      onCurve FIELD_PRIME CURVE_B x y ∧ ∃ c, bytes = toSec1 SECRET_KEY_BYTES x y c :=
  sec1_iff prime (by decide) _ (by decide) _ _ _ _

end Ecdsa.P384

namespace Ecdsa.P521
open LeanCrypto Wire Rust.P521

theorem sec1_accept (prime : PrimeFacts FIELD_PRIME) (x y : Nat) (bytes : Bytes) :
    fromSec1 SECRET_KEY_BYTES FIELD_PRIME CURVE_B bytes = some (x,y) ↔
      onCurve FIELD_PRIME CURVE_B x y ∧ ∃ c, bytes = toSec1 SECRET_KEY_BYTES x y c :=
  sec1_iff prime (by decide) _ (by decide) _ _ _ _

end Ecdsa.P521

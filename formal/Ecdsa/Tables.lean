import Ecdsa.Window

namespace Ecdsa.Tables

abbrev XY := Nat × Nat

/-- Laws at the affine interpretation of the point primitives. In particular,
    no scalar multiplication or table lookup is a primitive of this model. -/
structure Group (G : Type) where
  zero : G
  add : G → G → G
  left : ∀ p, add zero p = p
  comm : ∀ p q, add p q = add q p
  assoc : ∀ p q r, add (add p q) r = add p (add q r)
  coord : G → Option XY
  injective : ∀ p q, coord p = coord q → p = q
  infinity : coord zero = none
  opposite : ∀ p q x y z, coord p = some (x,y) → coord q = some (x,z) → y ≠ z → add p q = zero

variable {G : Type} (A : Group G)

namespace Group

def mul (g : G) : Nat → G
  | 0 => A.zero
  | n+1 => A.add (mul g n) g

theorem sum (g : G) (n m : Nat) : A.add (A.mul g n) (A.mul g m) = A.mul g (n+m) := by
  induction m with
  | zero => rw [mul, A.comm, A.left, Nat.add_zero]
  | succ m ih => rw [mul, ← A.assoc, ih, Nat.add_succ, mul]

theorem twice (g : G) (n : Nat) : A.add (A.mul g n) (A.mul g n) = A.mul g (2*n) := by
  rw [A.sum, Nat.two_mul]

/-- The finite flags are comparisons of affine coordinates (finite_flags).
    The two paths make different choices when both inputs are infinity. -/
def branch (secret : Bool) (p q : G) :=
  let select := if secret then secretSelect else publicSelect
  select p q A.zero (A.add p q) (A.add p p)
    ((A.coord p).map Prod.fst == (A.coord q).map Prod.fst)
    ((A.coord p).map Prod.snd == (A.coord q).map Prod.snd)
    (A.coord p).isNone (A.coord q).isNone

theorem branch_add (secret : Bool) (p q : G) : A.branch secret p q = A.add p q := by
  have nil (u : G) (h : A.coord u = none) : u = A.zero := A.injective u _ (h.trans A.infinity.symm)
  cases hp : A.coord p with
  | none =>
    rw [nil p hp]
    cases secret <;> simp [branch, secretSelect, publicSelect, A.infinity, A.left]
    exact fun h => (nil q h).symm
  | some a =>
    cases hq : A.coord q with
    | none =>
      rw [nil q hq, A.comm, A.left]
      cases secret <;> simp [branch, secretSelect, publicSelect, hp, A.infinity]
    | some b =>
      obtain ⟨x,y⟩ := a
      obtain ⟨u,v⟩ := b
      by_cases hx : x = u
      · subst u
        by_cases hy : y = v
        · subst v
          rw [A.injective p q (hp.trans hq.symm)]
          cases secret <;> simp [branch, secretSelect, publicSelect, hq]
        · cases secret <;> simp [branch, secretSelect, publicSelect, hp, hq, hy,
            A.opposite p q x y v hp hq hy]
      · cases secret <;> simp [branch, secretSelect, publicSelect, hp, hq, hx]

def odd (p : G) := oddMultiple (A.branch false) p (A.add p p)

theorem odd_entry (p : G) (j : Nat) : A.odd p j = A.mul p (2*j+1) := by
  unfold odd
  induction j with
  | zero => simp [oddMultiple, mul, A.left]
  | succ j ih =>
    rw [oddMultiple, ih, branch_add, ← A.assoc, ← mul, ← mul]
    congr 1

def tables (g q : G) : Window.Tables G where
  zero := A.zero
  pair a b := A.add (A.mul g a) (A.mul q b)
  double p := A.add p p
  addA p j := A.branch false p (A.odd g j)
  addB p j := A.branch false p (A.odd q j)
  start := by simp [mul, A.left]
  twice a b := by
    rw [A.assoc, ← A.assoc (A.mul q b), A.comm (A.mul q b) (A.mul g a),
      A.assoc (A.mul g a), ← A.assoc, A.twice, A.twice]
  plusA a b j _ := by
    rw [A.branch_add, A.odd_entry, A.assoc, A.comm (A.mul q b), ← A.assoc, A.sum]
  plusB a b j _ := by rw [A.branch_add, A.odd_entry, A.assoc, A.sum]

def joint (g q : G) (a b bits : Nat) :=
  Window.run (A.tables g q) a b bits (bits,0) (bits,0) A.zero

theorem joint_eq (g q : G) (a b bits : Nat) (ha : a < 2^bits) (hb : b < 2^bits) :
    A.joint g q a b bits = A.add (A.mul g a) (A.mul q b) :=
  Window.mul_add_public (A.tables g q) a b bits ha hb

end Group

/-- Uint::window, including the truncated left shift into the adjacent limb. -/
def window (k limbs i w : Nat) :=
  let t := k / 2^(64*(i/64))
  let s := i%64
  let lo := t % 2^64 / 2^s
  let hi := (2^(64-s) * (t / 2^64 % 2^64)) % 2^64
  (if s+w > 64 ∧ i/64+1 < limbs then lo ||| hi else lo) % 2^w

theorem window_eq (k limbs i w : Nat) (hw : w ≤ 4) (hi : i+w ≤ 64*limbs) :
    window k limbs i w = slice k i w := by
  let s := i%64
  let t := k / 2^(64*(i/64))
  have hs : s < 64 := Nat.mod_lt _ (by decide)
  have pack : 2^s * 2^(64-s) = 2^64 := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have eq : k / 2^i = t%2^64 / 2^s + 2^(64-s) * (t/2^64) := by
    have split : k / 2^i = t / 2^s := by
      unfold t s
      rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.div_add_mod]
    rw [split, ← Nat.add_mul_div_left _ _ (Nat.two_pow_pos s), ← Nat.mul_assoc, pack,
      Nat.mod_add_div]
  unfold slice
  rw [eq]
  change (if s+w > 64 ∧ i/64+1 < limbs then t%2^64 / 2^s |||
    (2^(64-s) * (t / 2^64 % 2^64)) % 2^64 else t%2^64 / 2^s) % 2^w = _
  split
  · have small : t%2^64 / 2^s < 2^(64-s) := by
      rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos s), Nat.mul_comm, pack]
      exact Nat.mod_lt _ (by decide)
    have truncate : (2^(64-s) * (t / 2^64 % 2^64)) % 2^64 =
        2^(64-s) * (t / 2^64 % 2^s) := by
      rw [← pack, Nat.mul_comm (2^s), Nat.mul_mod_mul_left, Nat.mul_comm (2^(64-s)) (2^s), pack,
        Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
    rw [truncate, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt small, Nat.add_comm,
      Nat.add_mod, Nat.add_mod (t%2^64 / 2^s) (2^(64-s)*(t/2^64))]
    congr 2
    rw [← Nat.mul_mod_mul_left, Nat.mul_comm (2^(64-s)) (2^s), pack,
      Nat.mod_mod_of_dvd _ (Nat.pow_dvd_pow 2 (by omega))]
  · have dvd : 2^w ∣ 2^(64-s) * (t / 2^64) :=
      Nat.dvd_mul_right_of_dvd (Nat.pow_dvd_pow 2 (by omega)) _
    rw [Nat.add_mod, Nat.mod_eq_zero_of_dvd dvd, Nat.add_zero, Nat.mod_mod]

def limbBit (k i : Nat) := ((k / 2^(64*(i/64)) % 2^64) >>> (i%64)) &&& 1

theorem bit_eq (k limbs i : Nat) (hi : i < 64*limbs) :
    limbBit k i = bit k i := by
  rw [limbBit, Nat.shiftRight_eq_div_pow, show 1 = 2^1-1 by decide, Nat.and_two_pow_sub_one_eq_mod]
  have h := window_eq k limbs i 1 (by decide) (by omega)
  simpa [window, slice, bit, show ¬ i%64+1 > 64 by omega] using h

theorem comb_digit (k limbs rows i : Nat) (fit : 3*rows ≤ 64*limbs) (hi : i < rows) :
    limbBit k i ||| (limbBit k (i+rows) <<< 1) ||| (limbBit k (i+2*rows) <<< 2) =
      digit k rows i := by
  rw [bit_eq k limbs _ (by omega), bit_eq k limbs _ (by omega), bit_eq k limbs _ (by omega)]
  rfl

theorem odd_index (k limbs top : Nat) (ht : top < 64*limbs) (hb : limbBit k top = 1) :
    let (lo,j) := oddWindow k top
    j < 8 ∧ window k limbs lo (top-lo+1) / 2 = j := by
  rw [bit_eq k limbs _ ht] at hb
  obtain ⟨left,right,small,val⟩ := odd_window k top hb
  refine ⟨small, ?_⟩
  rw [window_eq _ _ _ _ (by omega) (by omega), val]

end Ecdsa.Tables

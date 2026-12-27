import Ecdsa.Common
import Ecdsa.Tables

namespace Ecdsa.Tables

/-- Decoded projective X,Z. Finite points may use any invertible scale.
    The infinity representative need not use a particular X. -/
structure Projective {G : Type} (A : Group G) (p : Nat) where
  x : G → Nat
  z : G → Nat
  inf : ∀ q, A.coord q = none → z q = 0
  finite : ∀ q a b, A.coord q = some (a,b) →
    a < p ∧ z q ≠ 0 ∧ (∃ i, z q * i % p = 1) ∧ x q = a * z q^2 % p

variable {G : Type} {A : Group G} {p n radix bits : Nat} (P : Projective A p)

theorem cancel_scale {a b z i : Nat} (ha : a < p) (hb : b < p) (hz : z*i%p = 1) :
    a*z^2%p = b*z^2%p ↔ a = b := by
  have undo (v : Nat) (h : v < p) : (v*z^2%p)*i^2%p = v := by
    rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_mod_mod,
      Nat.pow_mod, hz, Nat.one_pow, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt h]
  constructor
  · intro eq
    exact (undo a ha).symm.trans ((congrArg (fun x => x*i^2%p) eq).trans (undo b hb))
  · exact fun h => congrArg (fun x => x*z^2%p) h

def hasX (alternate : Bool) (n radix r : Nat) (q : G) : Bool :=
  let matchesX := fun t => P.x q = t * P.z q^2 % p
  let alt := (r+n) % radix
  decide (P.z q ≠ 0 ∧ (matchesX r ∨ (alternate ∧ (r+n)/radix = 0 ∧ alt < p ∧ matchesX alt)))

theorem hasX_iff (r : Nat) (hr : r < n) (hn : n ≤ p) (hp : p < 2*n) (hb : p < radix) (q : G) :
    hasX P true n radix r q ↔ ∃ x y, A.coord q = some (x,y) ∧ x%n = r := by
  cases h : A.coord q with
  | none => simp [hasX, P.inf q h]
  | some xy =>
    obtain ⟨x,y⟩ := xy
    obtain ⟨hx,hz,⟨i,hi⟩,eq⟩ := P.finite q x y h
    have carry : (r+n)/radix = 0 ↔ r+n < radix := by
      rw [← Nat.lt_one_iff, Nat.div_lt_iff_lt_mul (by omega : 0 < radix), Nat.one_mul]
    simp only [hasX, decide_eq_true_eq, hz, ne_eq, not_false_eq_true, true_and, carry,
      eq, Option.some.injEq, Prod.mk.injEq]
    have target := signature_x hx hr hp hb (fun t => x * P.z q^2 % p = t * P.z q^2 % p)
      (fun _ ht => cancel_scale hx ht hi) hn
    by_cases fit : r+n < radix
    · simpa [fit, Nat.mod_eq_of_lt fit] using target
    · simpa [fit] using target

/-- The independent predicate uses an arbitrary modular inverse and the
    affine sum of two multiples. It does not use the window or X test. -/
def affineVerdict (A : Group G) (n : Nat) (g q : G) (e r s : Nat) : Prop :=
  ∃ w x y, s*w%n = 1 ∧
    A.coord (A.add (A.mul g (e*w%n)) (A.mul q (r*w%n))) = some (x,y) ∧ x%n = r

def verify (order alternate : Bool) (n radix bits : Nat) (g q : G) (e r s : Nat)
    (inverse : Nat → Nat) : Bool :=
  let u := e * inverse s % n
  let v := r * inverse s % n
  let point := if order then A.joint g q u v bits else A.joint g q v u bits
  hasX P alternate n radix r point

theorem verify_iff (hn : n ≤ p) (hp : p < 2*n) (hb : p < radix) (hw : n ≤ 2^bits)
    (g q : G) (e r s : Nat) (hr : valid n r) (hs : valid n s) (inverse : Nat → Nat)
    (hi : ∀ t, valid n t → t * inverse t % n = 1) :
    verify P true true n radix bits g q e r s inverse ↔ affineVerdict A n g q e r s := by
  have lim (v : Nat) := Nat.lt_of_lt_of_le (Nat.mod_lt v (by have := hr.2; omega : 0 < n)) hw
  simp only [verify, ite_true, A.joint_eq _ _ _ _ _ (lim _) (lim _), hasX_iff P r hr.2 hn hp hb]
  constructor
  · rintro ⟨x,y,h⟩
    exact ⟨inverse s,x,y,hi s hs,h⟩
  · rintro ⟨w,x,y,h,point,hx⟩
    have eq : inverse s % n = w % n := by
      calc
        _ = (inverse s * (s*w%n))%n := by rw [h, Nat.mul_one]
        _ = ((s*inverse s%n)*w)%n := by
          rw [Nat.mul_mod_mod, Nat.mod_mul_mod, ← Nat.mul_assoc, Nat.mul_comm (inverse s)]
        _ = _ := by rw [hi s hs, Nat.one_mul]
    refine ⟨x,y,?_,hx⟩
    rw [← Nat.mul_mod_mod, ← Nat.mul_mod_mod r, eq, Nat.mul_mod_mod, Nat.mul_mod_mod]
    exact point

end Ecdsa.Tables

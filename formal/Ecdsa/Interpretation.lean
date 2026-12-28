import Ecdsa.Signing
import Ecdsa.Conversion
import Ecdsa.PointCurves
import Ecdsa.P384Arithmetic
import Ecdsa.P521Arithmetic

namespace Ecdsa.Public
open Adapters.Sha2 Nonce Signing Tables

set_option exponentiation.threshold 528
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

/- Decode the indexed Montgomery exponentiation with the same final
   multiplication by one used by from_mont. -/
def montInv (limbs m windows a : Nat) :=
  Indexed.mul limbs m (Indexed.powPublic limbs m a (m - Rust.inverseSub) windows) 1

theorem montInv_spec {l m : Nat} (h : Indexed.Modulus l m) (hp : Indexed.Prime m)
    (k : Nat) (fit : (k+1)*4 ≤ 64*l) (top : m-2 < 16^(k+1)) (a : Nat) (ha : valid m a) :
    a * montInv l m k a % m = 1 := by
  have lim (x : Nat) : montEncode m l x < Indexed.B^l :=
    Nat.lt_trans (Nat.mod_lt _ (Nat.lt_trans (by decide) h.large)) h.fits
  rw [montInv, show Rust.inverseSub = 2 by decide, Indexed.pow_eq h _ _ _ fit top,
    Indexed.mul_eq h (lim _) h.large, mont_from _ _ _ _ h.large h.inverse,
    Nat.mul_mod_mod, Nat.mul_comm, ← Nat.pow_succ,
    show (m-2).succ = m-1 by have := h.large; omega, Indexed.fermat hp ha]

def invN (v : Variant) (a : Nat) := match v with
  | .sha384 => montInv Rust.P384.limbs Rust.P384.SCALAR_ORDER 95 a
  | .sha512 => montInv Rust.P521.limbs Rust.P521.SCALAR_ORDER 130 a

def invF (v : Variant) (a : Nat) := match v with
  | .sha384 => montInv Rust.P384.limbs Rust.P384.FIELD_PRIME 95 a
  | .sha512 =>
    let e := Rust.P521.FIELD_PRIME - Rust.inverseSub
    let top := P521.fieldTable a (Indexed.window Rust.P521.limbs e (130*4) 4)
    (Indexed.digits Rust.P521.limbs e 130).foldl (P521.fieldStep a) top

variable {v : Variant} {G : Type}

theorem scalar_inverse (hp : Indexed.Prime (order v)) (a : Nat) (ha : valid (order v) a) :
    a * invN v a % order v = 1 := by
  cases v
  · exact montInv_spec (P384.moduli _ (Or.inr rfl)) hp 95 (by decide) (by decide) a ha
  · exact montInv_spec P521.scalar_modulus hp 130 (by decide) (by decide) a ha

theorem field_inverse (hp : Indexed.Prime (prime v)) (a : Nat) (ha : valid (prime v) a) :
    a * invF v a % prime v = 1 := by
  cases v
  · exact montInv_spec (P384.moduli _ (Or.inl rfl)) hp 95 (by decide) (by decide) a ha
  · exact P521.field_inverse a hp ha

/-- SEC1 decompression uses the same primality premise as inversion. -/
theorem primeFacts {p : Nat} (hp : Indexed.Prime p) : Wire.PrimeFacts p := by
  constructor
  · intro y hy
    by_cases zero : y = 0
    · rw [zero, Nat.zero_pow (by omega : 0 < p), Nat.zero_mod]
    calc
      _ = y^(p-1+1) % p := by rw [Nat.sub_add_cancel (Nat.le_of_lt hp.1)]
      _ = y := by
        rw [Nat.pow_succ, ← Nat.mod_mul_mod, Indexed.fermat hp ⟨zero,hy⟩,
          Nat.one_mul, Nat.mod_eq_of_lt hy]
  · have opposite (u v : Nat) (hu : u < p) (lt : v < u)
        (eq : u^2 % p = v^2 % p) : u+v = p := by
      have factor : (u-v)*(u+v) = u^2-v^2 := by
        rw [Nat.sub_mul, Nat.mul_add, Nat.mul_add, Nat.mul_comm v u, Nat.pow_two, Nat.pow_two]
        omega
      have dvd := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq eq)
      rw [← factor] at dvd
      have sum := (hp.2 (u-v) (by omega) (by omega)).dvd_of_dvd_mul_left dvd
      have bound := Nat.le_of_dvd (by omega : 0 < u+v) sum
      apply Nat.le_antisymm _ bound
      apply Nat.le_of_not_gt
      intro ne
      have := Nat.le_of_dvd (by omega : 0 < u+v-p) (Nat.dvd_sub sum (Nat.dvd_refl p))
      omega
    intro u v hu hv eq
    rcases Nat.lt_trichotomy u v with h | h | h
    · exact Or.inr ((Nat.add_comm _ _).trans (opposite _ _ hv h eq.symm))
    · exact Or.inl h
    · exact Or.inr (opposite _ _ hu h eq)

namespace Scalar

def limbs : Variant → Nat
  | .sha384 => Rust.P384.limbs
  | .sha512 => Rust.P521.limbs

def windows : Variant → Nat
  | .sha384 => 95
  | .sha512 => 130

theorem modulus (v : Variant) : Indexed.Modulus (limbs v) (order v) := by
  cases v
  · exact P384.moduli _ (Or.inr rfl)
  · exact P521.scalar_modulus

def mul (v : Variant) := Indexed.mul (limbs v) (order v)
def enter (v : Variant) (a : Nat) := mul v a (Indexed.shiftConstant (limbs v) (order v) (limbs v*128))
def invert (v : Variant) (k : Nat) :=
  Indexed.powPublic (limbs v) (order v) k (order v - Rust.inverseSub) (windows v)
def mont (v : Variant) := montEncode (order v) (limbs v)

private theorem small (v : Variant) (a : Nat) : mont v a < order v :=
  Nat.mod_lt _ (Nat.lt_trans (by decide) (modulus v).large)

private theorem enter_eq (a : Nat) (ha : a < order v) : enter v a = mont v a :=
  (Indexed.conversions (modulus v) a (Nat.lt_trans ha (modulus v).fits)).1

private theorem mul_eq (v : Variant) (a b : Nat) :
    mul v (mont v a) (mont v b) = mont v (a*b) := by
  have h := modulus v
  rw [mul, Indexed.mul_eq h (Nat.lt_trans (small v _) h.fits) (small v _)]
  exact mont_product _ _ _ _ _ h.large h.inverse

private theorem add_eq (v : Variant) (a b : Nat) :
    Indexed.add (limbs v) (order v) (mont v a) (mont v b) = mont v (a+b) := by
  have bound := Nat.add_lt_add (small v a) (small v b)
  rw [Indexed.add_eq (modulus v) _ _ (by rw [Nat.two_mul]; exact bound)]
  unfold mont montEncode
  rw [Nat.mod_add_mod,Nat.add_mod_mod,Nat.add_mul]

private theorem leave_eq (v : Variant) (a : Nat) : mul v (mont v a) 1 = a % order v := by
  have h := modulus v
  rw [mul, Indexed.mul_eq h (Nat.lt_trans (small v _) h.fits) h.large]
  exact mont_from _ _ _ _ h.large h.inverse

private theorem invert_eq (v : Variant) (a : Nat) :
    invert v a = mont v (invN v a) := by
  have out : invN v a = mul v (invert v a) 1 := by cases v <;> rfl
  rw [out, invert, Indexed.pow_eq (modulus v) _ _ _ (by cases v <;> decide)
    (by cases v <;> decide)]
  change mont v _ = mont v (mul v (mont v _) 1)
  rw [leave_eq]
  unfold mont montEncode
  rw [Nat.mod_mul_mod]

/-- Both public scalar products enter Montgomery form, multiply by the
same encoded inverse, and leave it before the public window scan. -/
def quotient (v : Variant) (a s : Nat) := mul v (mul v (enter v a) (invert v s)) 1

theorem quotient_eq (a s : Nat) (ha : a < order v) :
    quotient v a s = a * invN v s % order v := by
  rw [quotient, enter_eq a ha, invert_eq, mul_eq, leave_eq]

def signStep (v : Variant) (x : Nat → Option Nat) (d e k : Nat) :=
  (x k).map fun a =>
    let r := Conversion.reduce (limbs v) a (order v)
    let product := mul v (enter v r) (enter v d)
    let sum := Indexed.add (limbs v) (order v) (enter v e) product
    (r, mul v (mul v (invert v k) sum) 1)

theorem signStep_eq (x : Nat → Option Nat) (d e : Nat) (hd : d < order v) (he : e < order v)
    (bounded : ∀ k a, x k = some a → a < prime v) :
    signStep v x d e = attempt v x (invN v) d e := by
  funext k
  unfold signStep attempt
  cases h : x k with
  | none => rfl
  | some a =>
    have hr := Nat.mod_lt a (Nat.lt_trans (by decide) (modulus v).large)
    have lowered := Conversion.reduce_eq (limbs v) a (order v)
      (Nat.lt_trans (bounded _ _ h) (by cases v <;> decide)) (by cases v <;> decide)
    have red := once a (order v) (Nat.lt_trans (bounded _ _ h) (by cases v <;> decide))
    simp only [Option.map_some, lowered, red, enter_eq _ hr, enter_eq _ hd, enter_eq _ he,
      invert_eq, mul_eq, add_eq, leave_eq]

end Scalar

def generator : Variant → XY
  | .sha384 => (Rust.P384.GENERATOR_X, Rust.P384.GENERATOR_Y)
  | .sha512 => (Rust.P521.GENERATOR_X, Rust.P521.GENERATOR_Y)

def table : Variant → Seven
  | .sha384 => P384.combTable
  | .sha512 => P521.combTable

/-- Laws of the affine group and its coordinate encoding. A finite point
can have any nonzero canonical projective scale. No signing, joint
multiplication, inverse or verification operation is an input. -/
structure Curve (v : Variant) (G : Type) where
  A : Group G
  F : Affine A (prime v)
  g : G
  base : A.coord g = some (generator v)
  exactOrder : ∀ d, A.mul g d = A.zero ↔ d % order v = 0
  finite : ∀ q x y, A.coord q = some (x,y) → Wire.onCurve (prime v) (coeff v) x y
  read : ∀ x y, Wire.onCurve (prime v) (coeff v) x y → A.coord (F.read (x,y)) = some (x,y)
  z : G → Nat
  scale : ∀ q x y, A.coord q = some (x,y) → valid (prime v) (z q)
  field : Indexed.Prime (prime v)
  scalar : Indexed.Prime (order v)

namespace Curve
variable (c : Curve v G)

include c in
theorem roots : Wire.PrimeFacts (prime v) := primeFacts c.field

def repr (q : G) : Signing.Point :=
  match c.A.coord q with
  | none => ⟨0,0,0⟩
  | some (x,y) => ⟨x * c.z q ^ 2 % prime v, y * c.z q ^ 3 % prime v, c.z q⟩

def projective : Projective c.A (prime v) where
  x q := (c.repr q).x
  z q := (c.repr q).z
  inf q h := by simp [repr, h]
  finite q x y h := by
    have hz := c.scale q x y h
    simp only [repr, h]
    exact ⟨(c.finite _ _ _ h).1,hz.1,⟨_,field_inverse c.field _ hz⟩,trivial⟩

private theorem unscale {p z i a : Nat} (ha : a < p) (hi : z * i % p = 1) (n : Nat) :
    a * z^n % p * i^n % p = a := by
  rw [Nat.mod_mul_mod, Nat.mul_assoc, ← Nat.mul_pow, ← Nat.mul_mod_mod,
    Nat.pow_mod, hi, Nat.one_pow, Nat.mul_mod_mod, Nat.mul_one, Nat.mod_eq_of_lt ha]

theorem affine_repr (q : G) :
    affine (prime v) (invF v) (c.repr q) = c.A.coord q := by
  cases h : c.A.coord q with
  | none => simp [repr, h, affine, affineWith]
  | some xy =>
    obtain ⟨x,y⟩ := xy
    have on := c.finite _ _ _ h
    have hz := c.scale _ _ _ h
    have hi := field_inverse c.field _ hz
    rw [coordinates _ _ _ (by simpa [repr,h] using hz.1)]
    simp only [repr, h, unscale on.1 hi 2, unscale on.2.1 hi 3]

theorem table_bound : bound c.F (table v) c.g ((bits v+2)/3) := by
  cases v
  · exact entries c.F c.base P384.certificate
  · exact entries c.F c.base P521.certificate

def fixedBase (d : Nat) :=
  combRows (comb c.F (table v) c.g _ c.table_bound) (d % order v) ((bits v+2)/3) 0

private theorem multiple (d w : Nat) :
    c.A.mul (c.A.mul c.g d) w = c.A.mul c.g (w*d) := by
  induction w with
  | zero => rw [Nat.zero_mul, Group.mul, Group.mul]
  | succ w ih => rw [Group.mul, ih, c.A.sum, Nat.succ_mul]

private theorem periodic (d : Nat) : c.A.mul c.g (d % order v) = c.A.mul c.g d := by
  have kill : c.A.mul c.g (order v * (d / order v)) = c.A.zero :=
    (c.exactOrder _).mpr (Nat.mul_mod_right _ _)
  calc
    _ = c.A.add (c.A.mul c.g (d % order v)) (c.A.mul c.g (order v * (d / order v))) := by
      rw [kill, c.A.comm, c.A.left]
    _ = _ := by rw [c.A.sum, Nat.mod_add_div]

theorem fixedBase_eq (d : Nat) : c.fixedBase d = c.A.mul c.g d := by
  have lim := Nat.lt_trans (Nat.mod_lt d (Nat.lt_trans (by decide) c.scalar.1)) (sizes v).2.1
  rw [fixedBase, mul_generator (bits v) _ lim]
  exact c.periodic d

def sumPoint (q : XY) (u w : Nat) :=
  c.A.add (c.A.mul c.g u) (c.A.mul (c.F.read q) w)

/-- The signing interface interpreted in the very same group used by
the verifier. The order law suffices even for unbounded scalar inputs. -/
def ops : Ops v where
  gen d := c.repr (c.fixedBase d)
  invF := invF v
  invN := invN v
  jointPoint q u w := c.repr (c.sumPoint q u w)
  exactOrder d := by
    rw [c.fixedBase_eq, ← c.exactOrder, ← (projection _ (invF v) _).2,
      (projection _ _ _).1, c.affine_repr]
    constructor
    · intro h
      apply c.A.injective
      rw [c.A.infinity]
      cases e : c.A.coord (c.A.mul c.g d) <;> simp_all
    · intro h
      rw [h, c.A.infinity]
      rfl
  curve d x y h := c.finite _ _ _ ((c.affine_repr _).symm.trans h)
  joint d q h u w := by
    rw [c.affine_repr, c.fixedBase_eq] at h
    rw [sumPoint, c.F.recover _ _ h, c.multiple, c.A.sum, c.fixedBase_eq, c.periodic]
  cancel q u w x h y hy := by
    rw [(projection _ _ _).1, c.affine_repr] at h
    obtain ⟨⟨a,b⟩,ha,rfl⟩ := Option.map_eq_some_iff.mp h
    have hi := field_inverse c.field _ (c.scale _ _ _ ha)
    simp only [repr,ha,Nat.mul_mod_mod]
    exact cancel_scale (c.finite _ _ _ ha).1 hy hi
  inverse := scalar_inverse c.scalar
  field := c.roots

end Curve
end Ecdsa.Public

import Ecdsa.Public
import Ecdsa.Jacobian

namespace Ecdsa.Live
open LeanCrypto Adapters.Sha2 Nonce Signing Tables Public

set_option exponentiation.threshold 528
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {v : Variant} {G : Type}

abbrev F (v : Variant) := Fin (prime v)
instance fieldNeZero (v : Variant) : NeZero (prime v) := ⟨by cases v <;> decide⟩
def num (v : Variant) (a : Nat) : F v := Fin.ofNat (prime v) a
def scale (v : Variant) : F v :=
  match v with
  | .sha384 => num _ ((2^64)^Rust.P384.limbs)
  | .sha512 => 1

def enc (x : F v) := (x * scale v).val

def mul (v : Variant) : Nat → Nat → Nat :=
  match v with
  | .sha384 => Indexed.mul Rust.P384.limbs Rust.P384.FIELD_PRIME
  | .sha512 => P521.fieldMul

def sq (v : Variant) (x : Nat) :=
  match v with
  | .sha384 => Indexed.reduce Rust.P384.limbs Rust.P384.FIELD_PRIME
      (Indexed.squareBuffer Rust.P384.limbs x)
  | .sha512 => P521.dispatch true Rust.P521.FIELD_PRIME (Indexed.squareBuffer Rust.P521.limbs x)

def plus (v : Variant) := Indexed.add (Scalar.limbs v) (prime v)
def minus (v : Variant) := Indexed.sub (Scalar.limbs v) (prime v)
def leave (v : Variant) (x : Nat) := match v with
  | .sha384 => mul .sha384 x 1
  | .sha512 => x

private theorem modulus (v : Variant) : Indexed.Modulus (Scalar.limbs v) (prime v) := by
  cases v
  · exact P384.moduli _ (.inl rfl)
  · constructor <;> decide

theorem enc_add (x y : F v) : plus v (enc x) (enc y) = enc (x+y) := by
  have h := Nat.add_lt_add (x*scale v).isLt (y*scale v).isLt
  unfold plus enc
  rw [Indexed.add_eq (modulus v) _ _ (by rw [Nat.two_mul]; exact h),
    show (x+y)*scale v = x*scale v + y*scale v by grind, Fin.val_add]

theorem enc_sub (x y : F v) : minus v (enc x) (enc y) = enc (x-y) := by
  have h := (y*scale v).isLt
  unfold minus enc
  rw [Indexed.sub_eq (modulus v) _ _ (Fin.isLt _) h,
    show (x-y)*scale v = x*scale v - y*scale v by grind, Fin.val_sub]
  rw [Nat.add_sub_assoc (Nat.le_of_lt h), Nat.add_comm]

private theorem mont (x : F .sha384) :
    enc x = montEncode Rust.P384.FIELD_PRIME Rust.P384.limbs x.val := by
  rw [enc,Fin.val_mul,scale,num,Fin.val_ofNat,Nat.mul_mod_mod]
  rfl

private theorem plain (x : F .sha512) : enc x = x.val := by
  rw [enc, scale, show x * 1 = x by grind]

/-- Generator constants enter P-384 by repeated doubling. Runtime
    coordinates enter via the squared radix. P-521 stores canonical residues. -/
def constant (v : Variant) (x : Nat) :=
  match v with
  | .sha384 => Indexed.shiftFrom Rust.P384.limbs Rust.P384.FIELD_PRIME x (Rust.P384.limbs*64)
  | .sha512 => x

def enter (v : Variant) (x : Nat) :=
  match v with
  | .sha384 => mul .sha384 x
      (Indexed.shiftConstant Rust.P384.limbs Rust.P384.FIELD_PRIME (Rust.P384.limbs*128))
  | .sha512 => Indexed.add Rust.P521.limbs Rust.P521.FIELD_PRIME (P521.lowWords x) (Indexed.limb x 8 / 512)

theorem constant_eq (x : F v) : constant v x.val = enc x := by
  cases v
  · rw [constant, Indexed.shift_from (P384.moduli _ (.inl rfl)) _ x.isLt,
      Nat.mul_comm Rust.P384.limbs, Nat.pow_mul, mont]
    rfl
  · exact (plain x).symm

theorem enter_eq (x : F v) : enter v x.val = enc x := by
  have fit := Nat.lt_trans x.isLt (modulus v).fits
  cases v
  · rw [enter,mul,(P384.convert _ _ (.inl rfl) fit).1,mont]
  · rw [enter,P521.field_convert _ fit,plain]
    exact Nat.mod_eq_of_lt x.isLt

theorem enc_mul (x y : F v) : mul v (enc x) (enc y) = enc (x*y) := by
  cases v
  · rw [mont,mont,mont,Fin.val_mul,mul,
      (P384.arithmetic _ _ _ (.inl rfl) x.isLt y.isLt).2.2.2.2]
    unfold montEncode prime
    rw [Nat.mod_mul_mod]
  · rw [plain,plain,plain,mul,P521.field_mul _ _ x.isLt y.isLt,Fin.val_mul]
    rfl

theorem enc_sq (x : F v) : sq v (enc x) = enc (x^2) := by
  rw [show x^2 = x*x by grind, ← enc_mul]
  cases v
  · have h := (x * scale .sha384).isLt
    have eq := P384.arithmetic _ _ _ (.inl rfl) h h
    exact eq.2.2.2.1.trans eq.2.2.1.symm
  · rw [sq, mul, plain, P521.field_square _ x.isLt,
      P521.field_mul _ _ x.isLt x.isLt, P521.product _ _ x.isLt x.isLt]

theorem leave_enc (x : F v) : leave v (enc x) = x.val := by
  cases v
  · have fit := Nat.lt_trans x.isLt (modulus .sha384).fits
    rw [leave, mont, mul, (P384.convert _ _ (.inl rfl) fit).2]
    exact Nat.mod_eq_of_lt x.isLt
  · exact plain x

@[simp] theorem enc_zero (v : Variant) : enc (0 : F v) = 0 := by
  rw [enc,show (0:F v) * scale v = 0 by grind]
  rfl

theorem enc_inj (x y : F v) : enc x = enc y ↔ x = y := by
  refine ⟨fun h => Fin.ext ?_, fun h => congrArg enc h⟩
  rw [← leave_enc x, ← leave_enc y, h]

@[simp] theorem enc_zero_iff (x : F v) : enc x = 0 ↔ x = 0 := by
  simpa using enc_inj x 0

def pack (x y z : F v) : Point := ⟨enc x,enc y,enc z⟩
def idPoint : Point := ⟨0,0,0⟩
def project (x y z : F v) := pack (x*z^2) (y*z^3) z

def double (v : Variant) (p : Point) : Point :=
  let (x,y,z) := Rust.doubleWith (plus v) (minus v) (mul v) (sq v) p.x p.y p.z
  if z = 0 then idPoint else ⟨x,y,z⟩

def add (v : Variant) (secret : Bool) (p q : Point) :=
  let (x,y,z,h,r) := Rust.add_distinctWith (plus v) (minus v) (mul v) (sq v)
    p.x p.y p.z q.x q.y q.z
  let select := if secret then secretSelect else publicSelect
  select p q idPoint ⟨x,y,z⟩ (double v p) (h == 0) (r == 0) (p.z == 0) (q.z == 0)

theorem double_decode (x y z : F v) :
    double v (pack x y z) =
      let (a,b,c) := Rust.double x y z
      if c = 0 then idPoint else pack a b c := by
  simp only [double, pack, Rust.double, Rust.doubleWith, enc_mul, enc_sq, enc_add,
    enc_sub, enc_zero_iff]
  rfl

theorem add_decode (secret : Bool) (x y z u w t : F v) :
    add v secret (pack x y z) (pack u w t) =
      let (a,b,c,h,r) := Rust.add_distinct x y z u w t
      let select := if secret then secretSelect else publicSelect
      select (pack x y z) (pack u w t) idPoint (pack a b c) (double v (pack x y z))
        (h == 0) (r == 0) (z == 0) (t == 0) := by
  have zero (s : F v) : (enc s == 0) = (s == 0) := by rw [Bool.eq_iff_iff]; simp
  simp only [add, pack, Rust.add_distinct, Rust.add_distinctWith, enc_mul, enc_sq, enc_add,
    enc_sub, zero]

variable (c : Curve v G)

/-- Affine group laws, independent of all projective scales and table states. -/
structure Laws : Prop where
  vertical : ∀ p x, c.A.coord p = some (x,0) → c.A.add p p = c.A.zero
  tangent : ∀ p (a b : F v), c.A.coord p = some (a.val,b.val) → b ≠ 0 →
    ∃ l : F v, l * (2*b) = 3*(a^2-1) ∧
      c.A.coord (c.A.add p p) = some ((l^2-2*a).val, (l*(a-(l^2-2*a))-b).val)
  chord : ∀ p q (a b d e : F v), c.A.coord p = some (a.val,b.val) →
    c.A.coord q = some (d.val,e.val) → a ≠ d →
    ∃ l : F v, l*(d-a) = e-b ∧
      c.A.coord (c.A.add p q) = some ((l^2-a-d).val, (l*(a-(l^2-a-d))-b).val)

/-- All stored infinities are the concrete all-zero identity. A finite
    state may have any invertible scale, including those produced by prior rows. -/
inductive Rep : Point → G → Prop
  | infinity : Rep idPoint c.A.zero
  | finite {p : G} (x y z : F v) (nz : z ≠ 0) (h : c.A.coord p = some (x.val,y.val)) :
      Rep (project x y z) p

theorem select {p q : Point} {a b : G} (hp : Rep c p a) (hq : Rep c q b) (bit : Bool) :
    Rep c (if bit then q else p) (if bit then b else a) := by
  cases bit
  · exact hp
  · exact hq

include c in
theorem field_unit (a : F v) (h : a ≠ 0) : ∃ i, a*i = 1 := by
  have inv := field_inverse c.field a.val ⟨fun e => h (Fin.ext e),a.isLt⟩
  refine ⟨num v (invF v a.val), Fin.ext ?_⟩
  rw [Fin.val_mul, num, Fin.val_ofNat, Nat.mul_mod_mod, inv]
  cases v <;> rfl

include c in
private theorem nonzero (a b : F v) (ha : a ≠ 0) (hb : b ≠ 0) : a*b ≠ 0 := by
  obtain ⟨i,hi⟩ := field_unit c a ha
  intro e
  apply hb
  grind

variable (laws : Laws c)

include laws in
theorem double_rep {p : Point} {a : G} (h : Rep c p a) :
    Rep c (double v p) (c.A.add a a) := by
  cases h with
  | infinity =>
    have zero : idPoint = pack (0:F v) 0 0 := by simp [pack,idPoint]
    rw [zero,double_decode,c.A.left]
    have z := double_infinity (0:F v) 0 0 (.inl rfl)
    dsimp only [Rust.double,Rust.doubleWith] at z ⊢
    rw [ite_eq_left z]
    exact .infinity
  | finite x y z nz h =>
    rw [project,double_decode]
    dsimp only
    by_cases hy : y = 0
    · subst y
      rw [ite_eq_left (double_infinity _ _ _ (.inr (by grind))), laws.vertical _ _ h]
      exact .infinity
    obtain ⟨l,slope,coord⟩ := laws.tangent _ x y h hy
    obtain ⟨hz,hx,hyy⟩ := double_affine x y z l slope
    have pos := nonzero c z z nz nz
    have pow : z^4 ≠ 0 := by
      rw [show z^4 = (z*z)*(z*z) by grind]
      exact nonzero c _ _ pos pos
    have alive := nonzero c _ _ (nonzero c 2 y (by cases v <;> decide) ‹y ≠ 0›) pow
    have live : (Rust.double (x*z^2) (y*z^3) z).2.2 ≠ 0 := fun e => alive (hz.symm.trans e)
    rw [ite_eq_right live]
    dsimp only [Rust.double,Rust.doubleWith] at hx hyy hz ⊢
    rw [hyy,hx,hz]
    exact .finite _ _ _ alive coord

private theorem left (secret : Bool) {q : Point} {b : G} (hq : Rep c q b) :
    Rep c (add v secret idPoint q) (c.A.add c.A.zero b) := by
  rw [c.A.left]
  cases hq with
  | infinity =>
    cases secret <;> simp [add, secretSelect, publicSelect, idPoint] <;> exact .infinity
  | finite x y z nz h =>
    have hz : (project x y z).z ≠ 0 := fun e => nz ((enc_zero_iff z).mp e)
    cases secret <;> simpa [add, secretSelect, publicSelect, idPoint, hz] using
      (Rep.finite x y z nz h)

private theorem right (secret : Bool) {p : Point} {a : G} (hp : Rep c p a) :
    Rep c (add v secret p idPoint) (c.A.add a c.A.zero) := by
  rw [c.A.comm]
  cases hp with
  | infinity => exact left c secret .infinity
  | finite x y z nz h =>
    have hz : (project x y z).z ≠ 0 := fun e => nz ((enc_zero_iff z).mp e)
    rw [c.A.left]
    cases secret <;> simpa [add, secretSelect, publicSelect, idPoint, hz] using
      (Rep.finite x y z nz h)

include laws in
theorem add_rep (secret : Bool) {p q : Point} {a b : G} (hp : Rep c p a) (hq : Rep c q b) :
    Rep c (add v secret p q) (c.A.add a b) := by
  cases hp with
  | infinity => exact left c secret hq
  | finite x y z nz h =>
    cases hq with
    | infinity => exact right c secret (.finite x y z nz h)
    | finite u w t nt k =>
      obtain ⟨i,hi⟩ := field_unit c z nz
      obtain ⟨j,hj⟩ := field_unit c t nt
      obtain ⟨sameX,sameY⟩ := finite_flags x y u w z t i j hi hj
      rw [project,project,add_decode]
      dsimp only [Rust.add_distinct, Rust.add_distinctWith] at sameX sameY ⊢
      by_cases hx : x = u
      · subst u
        by_cases hy : y = w
        · subst w
          have ab := c.A.injective _ _ (h.trans k.symm)
          subst b
          cases secret <;>
            simp only [secretSelect, publicSelect, beq_iff_eq.mpr (sameX.mpr rfl),
              beq_iff_eq.mpr (sameY.mpr rfl), beq_eq_false_iff_ne.mpr nz, beq_eq_false_iff_ne.mpr nt,
              ↓reduceIte, Bool.not_true, Bool.true_and, Bool.false_eq_true] <;>
            exact double_rep c laws (.finite _ _ _ nz h)
        · rw [c.A.opposite _ _ _ _ _ h k (fun eq => hy (Fin.ext eq))]
          cases secret <;>
            simp [secretSelect,publicSelect,sameX.mpr rfl, mt sameY.mp hy,nz,nt] <;>
            exact .infinity
      obtain ⟨l,slope,coord⟩ := laws.chord _ _ x y u w h k hx
      obtain ⟨_,_,hz,ax,ay⟩ := add_affine x y u w z t l slope
      dsimp only at hz ax ay
      have non : u-x ≠ 0 := by intro h; apply hx; grind
      have prod := nonzero c _ _ nz nt
      have cubed : (z*t)^3 ≠ 0 := by
        rw [show (z*t)^3 = z*t*(z*t)*(z*t) by grind]
        exact nonzero c _ _ (nonzero c _ _ prod prod) prod
      have alive := nonzero c _ _ non cubed
      cases secret <;>
        simp only [secretSelect,publicSelect,beq_eq_false_iff_ne.mpr (mt sameX.mp hx),
          beq_eq_false_iff_ne.mpr nz,beq_eq_false_iff_ne.mpr nt, Bool.false_and, Bool.not_false,
          Bool.false_eq_true,↓reduceIte] <;>
        rw [ay,ax,hz] <;>
        exact .finite _ _ _ alive coord

def decoded (v : Variant) (p : Point) : Point :=
  ⟨leave v p.x, leave v p.y, leave v p.z⟩

theorem decode_project (x y z : F v) :
    decoded v (project x y z) = ⟨x.val*z.val^2 % prime v,y.val*z.val^3 % prime v,z.val⟩ := by
  simp only [decoded,project,pack,leave_enc,Fin.val_mul,Fin.val_pow,Nat.mul_mod_mod]

theorem normalize {p : Point} {a : G} (h : Rep c p a) :
    affine (prime v) (invF v) (decoded v p) = c.A.coord a := by
  cases h with
  | infinity =>
    have h : leave v 0 = 0 := by simpa using leave_enc (0:F v)
    simp [decoded, idPoint, h, affine, affineWith, c.A.infinity]
  | finite x y z nz h =>
    have pos : z.val ≠ 0 := fun hz => nz (Fin.ext hz)
    have inv := field_inverse c.field z.val ⟨pos,z.isLt⟩
    rw [decode_project, h, coordinates _ _ _ pos]
    simp only [Curve.unscale x.isLt inv 2, Curve.unscale y.isLt inv 3]

end Ecdsa.Live

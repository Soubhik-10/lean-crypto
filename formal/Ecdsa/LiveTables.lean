import Ecdsa.Live

namespace Ecdsa.Live
open LeanCrypto Adapters.Sha2 Nonce Signing Tables Public

set_option exponentiation.threshold 528
set_option maxRecDepth 4096
set_option maxHeartbeats 1200000

variable {v : Variant} {G : Type} (c : Curve v G) (laws : Laws c)

def fromXY (v : Variant) (xy : XY) : Point :=
  ⟨enter v (num v xy.1).val, enter v (num v xy.2).val, enter v (1 : F v).val⟩

theorem fromXY_rep {a : G} {xy : XY} (h : c.A.coord a = some xy) :
    Rep c (fromXY v xy) a := by
  obtain ⟨x,y⟩ := xy
  have ok := c.finite _ _ _ h
  have coord : c.A.coord a = some ((num v x).val,(num v y).val) := by
    rw [num,num,Fin.val_ofNat,Fin.val_ofNat,Nat.mod_eq_of_lt ok.1,Nat.mod_eq_of_lt ok.2.1,h]
  have one (x : F v) : x*(1:F v)^2 = x := by grind
  have cube (x : F v) : x*(1:F v)^3 = x := by grind
  simpa only [project,fromXY,pack,enter_eq,one,cube] using
    (Rep.finite (num v x) (num v y) 1 (by cases v <;> decide) coord)

/-- The scan uses the actual seven coordinate pairs and encoded field one.
    The zero digit selects the all-zero identity. -/
def tablePoint (v : Variant) (xy : XY) : Point :=
  ⟨constant v (num v xy.1).val, constant v (num v xy.2).val, constant v (1 : F v).val⟩

theorem tablePoint_eq (v : Variant) (xy : XY) : tablePoint v xy = fromXY v xy := by
  simp only [tablePoint,constant_eq,fromXY,enter_eq]

def slot (v : Variant) (d : Nat) :=
  if d = 0 then idPoint else tablePoint v (pick (table v) d)

theorem slot_rep (d : Nat) (hd : d < 8) :
    Rep c (slot v d) (scan c.F (table v) d) := by
  have coord : c.A.coord (c.A.mul c.g (weight ((bits v+2)/3) d)) =
      if d = 0 then none else some (pick (table v) d) := by
    cases v
    · exact entry_coords c.F c.base P384.certificate d hd
    · exact entry_coords c.F c.base P521.certificate d hd
  rw [slot]
  split
  next h => rw [scan,ite_eq_left h]; exact .infinity
  next h =>
    rw [ite_eq_right h] at coord
    rw [tablePoint_eq,c.table_bound d hd]
    exact fromXY_rep c coord

def rows (v : Variant) (d : Nat) : Nat → Nat → Point
  | 0, _ => idPoint
  | n+1, i => add v true (double v (rows v d n (i+1))) (slot v (digit d ((bits v+2)/3) i))

include laws in
theorem rows_rep (d n i : Nat) :
    Rep c (rows v d n i) (combRows (comb c.F (table v) c.g _ c.table_bound) d n i) := by
  induction n generalizing i with
  | zero => exact .infinity
  | succ n ih =>
    rw [rows, combRows]
    simp only [comb, Group.branch_add]
    exact add_rep c laws true (double_rep c laws (ih _)) (slot_rep c _ (digit_lt _ _ _))

def base (v : Variant) (d : Nat) := rows v (d % order v) ((bits v+2)/3) 0

include laws in
theorem base_rep (d : Nat) : Rep c (base v d) (c.fixedBase d) :=
  rows_rep c laws _ _ _

def odd (v : Variant) (p : Point) := oddMultiple (add v false) p (double v p)

include laws in
theorem odd_rep {p : Point} {a : G} (hp : Rep c p a) (j : Nat) :
    Rep c (odd v p j) (c.A.odd a j) := by
  unfold odd Group.odd
  induction j with
  | zero => exact hp
  | succ j ih =>
    rw [oddMultiple,oddMultiple,c.A.branch_add]
    exact add_rep c laws false ih (double_rep c laws hp)

/-- Each set bit updates its own pending slot. The two additions at a
    shared low bit occur in source order, with a single doubling. -/
def run (v : Variant) (p q : Point) (a b : Nat) :
    Nat → Window.Slot → Window.Slot → Point → Point
  | 0, _, _, r => r
  | i+1, sa, sb, r =>
    let u := Window.choose a i sa
    let w := Window.choose b i sb
    let r := double v r
    let r := if i = u.1 then add v false r (odd v p u.2) else r
    let r := if i = w.1 then add v false r (odd v q w.2) else r
    run v p q a b i u w r

include laws in
theorem run_rep {p q : Point} {x y : G} (hp : Rep c p x) (hq : Rep c q y)
    (a b n : Nat) (sa sb : Window.Slot) {r : Point} {z : G} (hr : Rep c r z) :
    Rep c (run v p q a b n sa sb r) (Window.run (c.A.tables x y) a b n sa sb z) := by
  induction n generalizing sa sb r z with
  | zero => exact hr
  | succ i ih =>
    rw [run, Window.run]
    apply ih
    simp only [Group.tables, Group.branch_add]
    split
    · apply add_rep c laws false _ (odd_rep c laws hq _)
      split
      · exact add_rep c laws false (double_rep c laws hr) (odd_rep c laws hp _)
      · exact double_rep c laws hr
    split
    · exact add_rep c laws false (double_rep c laws hr) (odd_rep c laws hp _)
    · exact double_rep c laws hr

def joint (v : Variant) (q : XY) (a b : Nat) :=
  run v (tablePoint v (table v).a) (fromXY v q) a b (bits v) (bits v,0) (bits v,0) idPoint

include laws in
theorem joint_rep {q : XY} {y : G} (hq : c.A.coord y = some q) (a b : Nat) :
    Rep c (joint v q a b) (c.A.joint (c.F.read (table v).a) y a b (bits v)) := by
  have g : c.A.coord c.g = some (table v).a := by
    rw [show (table v).a = generator v by cases v <;> rfl]
    exact c.base
  rw [joint,tablePoint_eq,c.F.recover _ _ g]
  exact run_rep c laws (fromXY_rep c g) (fromXY_rep c hq) _ _ _ _ _ .infinity

def compare (v : Variant) (p : Point) (r : Nat) : Bool :=
  if p.z = 0 then false else
  let check := fun t => p.x = mul v (enter v (num v t).val) (sq v p.z)
  decide (check r ∨ (r + order v < radix v ∧ r + order v < prime v ∧ check (r + order v)))

theorem compare_eq {p : Point} {a : G} (h : Rep c p a) {r : Nat} (hr : r < order v) :
    compare v p r = hasX c.projective true (order v) (radix v) r a := by
  apply Bool.eq_iff_iff.mpr
  rw [hasX_iff c.projective r hr (by cases v <;> decide)
    (by cases v <;> decide) (by cases v <;> decide)]
  cases h with
  | infinity => simp [compare, idPoint, c.A.infinity]
  | finite x y z nz h =>
    obtain ⟨i,hi⟩ := field_unit c z nz
    have cancel (t : Nat) (ht : t < prime v) :
        enc (x*z^2) = mul v (enter v (num v t).val) (sq v (enc z)) ↔ x.val = t := by
      rw [enter_eq,enc_sq,enc_mul,enc_inj,scaled_x _ _ z i hi,(to_affine x y z i hi).1,
        Fin.ext_iff,num,Fin.val_ofNat,Nat.mod_eq_of_lt ht]
    have alive : (project x y z).z ≠ 0 := fun e => nz ((enc_zero_iff z).mp e)
    rw [compare,ite_eq_right alive]
    have ok := signature_x x.isLt hr (by cases v <;> decide)
      (show prime v < radix v by cases v <;> decide) _ cancel (by cases v <;> decide)
    constructor
    · intro hit
      exact ⟨_,_,h,ok.mp (of_decide_eq_true hit)⟩
    · rintro ⟨a,b,h',ha⟩
      cases Option.some.inj (h'.symm.trans h)
      exact decide_eq_true (ok.mpr ha)

def native (v : Variant) (q : XY) (e r s : Nat) :=
  compare v (joint v q (Scalar.quotient v e s) (Scalar.quotient v r s)) r

include laws in
theorem native_eq {q : XY} {a : G} (h : c.A.coord a = some q) (e r s : Nat) (hr : r < order v) :
    native v q e r s = c.native a e r s := by
  simp only [native, Curve.native, source_schedule.1, source_schedule.2, ↓reduceIte]
  exact compare_eq c (joint_rep c laws h _ _) hr

def verify (v : Variant) (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes) : Bool :=
  match unpack v fmt sig, Wire.fromSec1 (width v) (prime v) (coeff v) key with
  | some bs, some q =>
    match verifyInput v (digest i) with
    | some e => native v q e (decode (bs.take (width v))) (decode (bs.drop (width v)))
    | none => false
  | _, _ => false

include laws in
theorem verify_eq (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes) :
    verify v fmt key i sig = c.verify fmt key i sig := by
  unfold verify Curve.verify Curve.parseKey
  cases packet : unpack v fmt sig with
  | none => rfl
  | some bs =>
    obtain ⟨⟨_,hr,_⟩,_⟩ := (unpack_iff _ _ _ _).mp packet
    cases read : Wire.fromSec1 (width v) (prime v) (coeff v) key with
    | none => rfl
    | some q =>
      obtain ⟨x,y⟩ := q
      have ok := (Wire.sec1_iff c.roots (by cases v <;> decide)
        (width v) (by cases v <;> decide) (coeff v) x y key).mp read
      cases verifyInput v (digest i) with
      | none => rfl
      | some e => exact native_eq c laws (c.read x y ok.1) e _ _ hr.2

def liveX (v : Variant) (k : Nat) :=
  affineX (prime v) (invF v) (decoded v (base v k))

include laws in
theorem liveX_eq : liveX v = xCoord c.ops := by
  funext k
  change affineX (prime v) (invF v) (decoded v (base v k)) = affineX _ (invF v) (c.repr (c.fixedBase k))
  rw [(projection _ _ _).1,(projection _ _ _).1,normalize c (base_rep c laws k),c.affine_repr]

def encodedKey (k : Key v) (compressed : Bool) :=
  let q := (affine (prime v) (invF v) (decoded v (base v k.val))).getD (0,0)
  Wire.toSec1 (width v) q.1 q.2 compressed

include laws in
theorem public_eq (k : Key v) (compressed : Bool) : encodedKey k compressed = publicKey c.ops k compressed := by
  unfold encodedKey
  rw [normalize c (base_rep c laws k), ← c.affine_repr]
  rfl

def traceSign (k : Key v) (msg : Bytes) (entropy : Field (width v)) (n : Nat) :=
  let e := digestScalar v (Nonce.hash v msg)
  let material := encode k.val (width v) ++ encode e (width v) ++ entropy.toList
  attempts (trace v (Scalar.signStep v (liveX v) k.val e) (seed v material) n)

def Verdict (v : Variant) : Prop :=
  ∀ {G : Type} (c : Curve v G), Laws c → ∀ fmt key i sig,
    verify v fmt key i sig ↔ c.accepts fmt key i sig

def RoundTrip (v : Variant) : Prop :=
  ∀ {G : Type} (c : Curve v G), Laws c → ∀ draws (k : Key v) msg entropy n r s,
    sample (order v) (bits v) draws = some k.val →
    traceSign k msg entropy n = .signed r s →
    generate v draws = some k ∧ ∃ out,
      signBytes c.ops k msg (some entropy) n = some out ∧ out.toList = serialize v r s ∧
      ∀ fmt compressed, verify v fmt (encodedKey k compressed)
        (.message msg) (packet v fmt out.toList)

theorem verdict (v : Variant) : Verdict v := by
  intro G c laws fmt key i sig
  rw [verify_eq c laws, c.verdict]

theorem roundtrip (v : Variant) : RoundTrip v := by
  intro G c laws draws k msg entropy n r s hit signed
  rw [traceSign,liveX_eq c laws] at signed
  obtain ⟨generated,out,ok,bytes,proof⟩ := c.generated draws k msg entropy n r s hit signed
  refine ⟨generated,out,ok,bytes,?_⟩
  intro fmt compressed
  rw [verify_eq c laws,public_eq c laws]
  exact proof fmt compressed

theorem p384 : Verdict .sha384 ∧ RoundTrip .sha384 := ⟨verdict _, roundtrip _⟩
theorem p521 : Verdict .sha512 ∧ RoundTrip .sha512 := ⟨verdict _, roundtrip _⟩

end Ecdsa.Live

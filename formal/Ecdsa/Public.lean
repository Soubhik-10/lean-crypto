import Ecdsa.Interpretation

namespace Ecdsa.Public
open LeanCrypto Adapters.Sha2 Nonce Signing Tables

set_option exponentiation.threshold 528
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000

variable {v : Variant} {G : Type}

/-- DER is the explicit Signature::from_der adapter. The byte-slice
verification functions themselves accept raw signatures only. -/
inductive Format
  | raw
  | der (read : Bytes → Option (Bytes × Bytes)) (rd : Wire.Reader read)

def unpack (v : Variant) (fmt : Format) (sig : Bytes) : Option Bytes :=
  match fmt with
  | .raw => fromSlice (width v) (order v) sig
  | .der read _ => der (width v) (order v) (read sig)

def packet (v : Variant) (fmt : Format) (bs : Bytes) : Bytes :=
  match fmt with
  | .raw => bs
  | .der _ _ => Wire.canonical (bs.take (width v)) (bs.drop (width v))

def wellFormed (v : Variant) (fmt : Format) (sig bs : Bytes) : Prop :=
  raw (width v) (order v) bs.length (decode (bs.take (width v))) (decode (bs.drop (width v))) ∧
    sig = packet v fmt bs

theorem unpack_iff (v : Variant) (fmt : Format) (sig bs : Bytes) :
    unpack v fmt sig = some bs ↔ wellFormed v fmt sig bs := by
  cases fmt with
  | raw =>
    simp only [unpack, raw_accept, wellFormed, packet]
    exact ⟨fun ⟨h,e⟩ => ⟨e ▸ h,e⟩,fun ⟨h,e⟩ => ⟨e.symm ▸ h,e⟩⟩
  | der read rd =>
    have wr : Wire.Writer Wire.canonical := by intro r s _ _ _ _; rfl
    rw [unpack, Wire.signature_iff rd wr _ _ (by cases v <;> decide), raw_accept]
    simp only [wellFormed, packet, and_true, eq_comm (a := sig)]

inductive Input (v : Variant)
  | message (msg : Bytes)
  | prehash (digest : Field (size v))

def digest : Input v → Bytes
  | .message msg => Nonce.hash v msg
  | .prehash d => d.toList

theorem digest_eq (i : Input v) :
    verifyInput v (digest i) = some (decode (digest i) % order v) := by
  apply (fixed v (digest i) _).2
  cases i with
  | message msg => exact hash_size v msg
  | prehash d => simp [digest]

theorem components (v : Variant) (fmt : Format) (r s : Nat)
    (hr : valid (order v) r) (hs : valid (order v) s) :
    unpack v fmt (packet v fmt (serialize v r s)) = some (serialize v r s) ∧
    decode ((serialize v r s).take (width v)) = r ∧
    decode ((serialize v r s).drop (width v)) = s := by
  have fit : order v ≤ 256^width v := Nat.le_trans (Nat.le_of_lt (sizes v).2.1) (sizes v).2.2.1
  obtain ⟨lr,dr⟩ := codec _ r (Nat.lt_of_lt_of_le hr.2 fit)
  obtain ⟨ls,ds⟩ := codec _ s (Nat.lt_of_lt_of_le hs.2 fit)
  have t := List.take_left (l₁ := encode r (width v)) (l₂ := encode s (width v))
  have d := List.drop_left (l₁ := encode r (width v)) (l₂ := encode s (width v))
  rw [lr] at t d
  rw [unpack_iff, wellFormed, serialize, t, d, dr, ds]
  exact ⟨⟨⟨by rw [List.length_append, lr, ls, Nat.two_mul],hr,hs⟩,rfl⟩,rfl,rfl⟩

private theorem inverse_sum {n s t w z : Nat} (pair : t + s = n)
    (hw : s*w%n = 1) (hz : t*z%n = 1) : (w+z)%n = 0 := by
  have zero : (s*w + s*z)%n = 0 := by
    rw [← Nat.mod_add_mod, hw, ← hz, Nat.mod_add_mod, ← Nat.add_mul, pair, Nat.mul_mod_right]
  calc
    _ = (s*w%n)*(w+z)%n := by rw [hw,Nat.one_mul]
    _ = w*((s*w+s*z)%n)%n := by
      rw [Nat.mod_mul_mod, Nat.mul_mod_mod, ← Nat.mul_add s, Nat.mul_comm s w, Nat.mul_assoc]
    _ = _ := by rw [zero,Nat.mul_zero,Nat.zero_mod]

namespace Curve
variable (c : Curve v G)

def native (q : G) (e r s : Nat) : Bool :=
  let g := c.F.read (table v).a
  let u := Scalar.quotient v e s
  let w := Scalar.quotient v r s
  let p := if Rust.publicOrder then c.A.joint g q u w (bits v) else c.A.joint g q w u (bits v)
  hasX c.projective Rust.alternate (order v) (radix v) r p

theorem native_eq (q : G) (e r s : Nat) (he : e < order v) (hr : valid (order v) r) :
    c.native q e r s = Tables.verify c.projective Rust.publicOrder Rust.alternate
      (order v) (radix v) (bits v) (c.F.read (table v).a) q e r s (invN v) := by
  rw [native, Scalar.quotient_eq e s he, Scalar.quotient_eq r s hr.2]
  rfl

theorem native_iff (q : G) (e r s : Nat) (he : e < order v)
    (hr : valid (order v) r) (hs : valid (order v) s) :
    c.native q e r s ↔ affineVerdict c.A (order v) c.g q e r s := by
  rw [c.native_eq _ _ _ _ he hr]
  cases v
  · exact P384.verify_digest c.F c.g c.base c.projective q e r s hr hs _ (scalar_inverse c.scalar)
  · exact P521.verify_digest c.F c.g c.base c.projective q e r s hr hs _ (scalar_inverse c.scalar)

/-- The signing model's projected comparison agrees with the window
verifier, including infinity and the second candidate x = r+n. -/
theorem shared (q : XY) (e r s : Nat) (he : e < order v) (hr : valid (order v) r) :
    c.native (c.F.read q) e r s =
      matchesX v (c.ops.jointPoint q (e * c.ops.invN s % order v) (r * c.ops.invN s % order v)) r := by
  have gen : c.F.read (table v).a = c.g := by
    rw [show (table v).a = generator v by cases v <;> rfl]
    exact c.F.recover _ _ c.base
  have lim (t : Nat) := Nat.lt_trans (Nat.mod_lt t (Nat.lt_trans (by decide) c.scalar.1)) (sizes v).2.1
  apply Bool.eq_iff_iff.mpr
  rw [c.native_eq _ _ _ _ he hr, Tables.verify, gen, source_schedule.1, source_schedule.2, ite_eq_left rfl,
    c.A.joint_eq _ _ _ _ _ (lim _) (lim _),
    hasX_iff c.projective r hr.2 (by cases v <;> decide) (by cases v <;> decide)
      (by cases v <;> decide), projected c.ops _ _ _ _ hr.2, (projection _ _ _).1]
  change _ ↔ (match (affine (prime v) (invF v) (c.repr (c.sumPoint q _ _))).map Prod.fst with
    | none => false | some a => a % order v == r) = true
  rw [c.affine_repr, sumPoint]
  dsimp only [ops]
  cases c.A.coord (c.A.add (c.A.mul c.g (e * invN v s % order v))
      (c.A.mul (c.F.read q) (r * invN v s % order v))) with
  | none => simp
  | some xy => cases xy; simp

/-- Extra geometric laws used only to compare opposite s values.
Every key lies in the subgroup annihilated by n. Inverse finite points
have the same affine x coordinate. -/
structure Opposites (c : Curve v G) : Prop where
  annihilate : ∀ q, c.A.mul q (order v) = c.A.zero
  reflect : ∀ a b x y, c.A.coord a = some (x,y) → c.A.add a b = c.A.zero →
    ∃ z, c.A.coord b = some (x,z)

private theorem opposite_verdict (law : c.Opposites) (q : G) (e r s t : Nat)
    (ht : valid (order v) t) (pair : t+s = order v)
    (ok : affineVerdict c.A (order v) c.g q e r s) :
    affineVerdict c.A (order v) c.g q e r t := by
  obtain ⟨w,x,y,hw,hxy,hx⟩ := ok
  let z := invN v t
  have hz : t*z % order v = 1 := scalar_inverse c.scalar t ht
  have zero := inverse_sum pair hw hz
  have cancel (a : G) (d : Nat) :
      c.A.add (c.A.mul a (d*w % order v)) (c.A.mul a (d*z % order v)) = c.A.zero := by
    have h : (d*w % order v + d*z % order v) % order v = 0 := by
      rw [Nat.mod_add_mod, Nat.add_mod_mod, ← Nat.mul_add, ← Nat.mul_mod_mod,
        zero, Nat.mul_zero, Nat.zero_mod]
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero h
    rw [c.A.sum,hk]
    clear hk
    induction k with
    | zero => rw [Nat.mul_zero,Group.mul]
    | succ k ih => rw [Nat.mul_succ, ← c.A.sum, ih, c.A.left, law.annihilate]
  obtain ⟨b,hb⟩ := law.reflect _ (c.A.add (c.A.mul c.g (e*z%order v))
      (c.A.mul q (r*z%order v))) _ _ hxy (by
    rw [c.A.assoc, ← c.A.assoc (c.A.mul q _), c.A.comm (c.A.mul q _)
      (c.A.mul c.g _), c.A.assoc (c.A.mul c.g _), ← c.A.assoc, cancel, cancel, c.A.left])
  exact ⟨z,x,b,hz,hb,hx⟩

def keySpec (key : Bytes) (q : G) : Prop :=
  ∃ x y, c.A.coord q = some (x,y) ∧ Wire.onCurve (prime v) (coeff v) x y ∧
    ∃ compressed, key = Wire.toSec1 (width v) x y compressed

def parseKey (key : Bytes) :=
  (Wire.fromSec1 (width v) (prime v) (coeff v) key).map c.F.read

theorem parseKey_iff (key : Bytes) (q : G) : c.parseKey key = some q ↔ c.keySpec key q := by
  have sec (x y : Nat) := Wire.sec1_iff c.roots (by cases v <;> decide)
    (width v) (by cases v <;> decide) (coeff v) x y key
  rw [parseKey, Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨x,y⟩,h,rfl⟩
    exact ⟨x,y,c.read _ _ ((sec _ _).mp h).1,(sec _ _).mp h⟩
  · rintro ⟨x,y,h,on⟩
    exact ⟨(x,y),(sec _ _).mpr on,c.F.recover _ _ h⟩

def verify (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes) : Bool :=
  match unpack v fmt sig, c.parseKey key with
  | some bs, some q =>
    match verifyInput v (digest i) with
    | some e => c.native q e (decode (bs.take (width v))) (decode (bs.drop (width v)))
    | none => false
  | _, _ => false

theorem both_representatives (law : c.Opposites) (fmt : Format) (key : Bytes) (i : Input v)
    (r s : Nat) (hr : valid (order v) r) (hs : valid (order v) s) :
    c.verify fmt key i (packet v fmt (serialize v r s)) =
    c.verify fmt key i (packet v fmt (serialize v r (order v-s))) := by
  have ht := (both_s (w := width v) hr hs).2.2.2
  obtain ⟨a,b,d⟩ := components v fmt r s hr hs
  obtain ⟨a',b',d'⟩ := components v fmt r _ hr ht
  simp only [verify,a,a',digest_eq]
  cases c.parseKey key with
  | none => rfl
  | some q =>
    apply Bool.eq_iff_iff.mpr
    have he := Nat.mod_lt (decode (digest i)) (Nat.lt_trans (by decide) c.scalar.1)
    simp only [b,d,b',d',c.native_iff q _ r s he hr hs,c.native_iff q _ r _ he hr ht]
    exact ⟨c.opposite_verdict law q _ r _ _ ht (Nat.sub_add_cancel (Nat.le_of_lt hs.2)),
      c.opposite_verdict law q _ r _ _ hs (Nat.add_sub_of_le (Nat.le_of_lt hs.2))⟩

/-- Independent predicate using canonical encodings, the supplied digest
or one message hash and the affine sum with any modular inverse. -/
def accepts (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes) : Prop :=
  ∃ bs, wellFormed v fmt sig bs ∧ ∃ q, c.keySpec key q ∧
    affineVerdict c.A (order v) c.g q (decode (digest i) % order v)
      (decode (bs.take (width v))) (decode (bs.drop (width v)))

theorem verdict (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes) :
    c.verify fmt key i sig ↔ c.accepts fmt key i sig := by
  simp only [verify, digest_eq, accepts, ← unpack_iff, ← parseKey_iff]
  cases h : unpack v fmt sig with
  | none => simp
  | some bs =>
    obtain ⟨⟨_,hr,hs⟩,_⟩ := (unpack_iff _ _ _ _).mp h
    cases c.parseKey key with
    | none => simp
    | some q =>
      have he := Nat.mod_lt (decode (digest i)) (Nat.lt_trans (by decide) c.scalar.1)
      simp [c.native_iff q _ _ _ he hr hs]

def rawMessage (key msg sig : Bytes) := c.verify .raw key (.message msg) sig

theorem checkRaw_eq (key msg sig : Bytes) :
    c.rawMessage key msg sig = checkRaw c.ops key msg sig := by
  rw [rawMessage, verify, digest_eq, checkRaw, parseKey]
  cases h : fromSlice (width v) (order v) sig with
  | none => simp [unpack,h]
  | some bs =>
    obtain ⟨⟨_,hr,_⟩,_⟩ := (unpack_iff v .raw sig bs).mp h
    cases Wire.fromSec1 (width v) (prime v) (coeff v) key with
    | none => simp [unpack,h]
    | some q =>
      simp only [unpack,h,Option.map_some,digest]
      exact c.shared q _ _ _ (Nat.mod_lt _ (Nat.lt_trans (by decide) c.scalar.1)) hr

theorem prehash_eq (fmt : Format) (key msg sig : Bytes) (d : Field (size v))
    (same : d.toList = Nonce.hash v msg) :
    c.verify fmt key (.prehash d) sig = c.verify fmt key (.message msg) sig := by
  simp only [verify, digest, same]

private theorem parse_public (k : Key v) (b : Bool) : c.parseKey (publicKey c.ops k b) = some (c.F.read (pubPoint c.ops k)) := by
  rw [parseKey, publicKey, Wire.sec1_roundtrip c.roots (by cases v <;> decide)
    _ (by cases v <;> decide) _ _ _ (constructed c.ops k).2 b, Option.map_some]

theorem reencode (k : Key v) (msg bs : Bytes)
    (ok : c.rawMessage (publicKey c.ops k false) msg bs)
    (fmt : Format) (compressed : Bool) :
    c.verify fmt (publicKey c.ops k compressed) (.message msg) (packet v fmt bs) := by
  rw [rawMessage,verify,c.parse_public] at ok
  cases h : unpack v .raw bs with
  | none => simp [h] at ok
  | some raw =>
    obtain ⟨valid,eq⟩ := (unpack_iff _ _ _ _).mp h
    change bs = raw at eq
    subst raw
    rw [h] at ok
    rw [verify, c.parse_public, (unpack_iff v fmt (packet v fmt bs) bs).mpr ⟨valid,rfl⟩]
    exact ok

def signingTrace (k : Key v) (msg : Bytes) (entropy : Field (width v)) (n : Nat) :=
  let e := digestScalar v (Nonce.hash v msg)
  let material := encode k.val (width v) ++ encode e (width v) ++ entropy.toList
  attempts (trace v (Scalar.signStep v (xCoord c.ops) k.val e) (seed v material) n)

private theorem x_bound (i a : Nat) (ha : xCoord c.ops i = some a) : a < prime v := by
  rw [xCoord, (projection _ _ _).1] at ha
  obtain ⟨⟨x,y⟩,h,rfl⟩ := Option.map_eq_some_iff.mp ha
  exact (c.ops.curve _ _ _ h).1

theorem signingTrace_eq (k : Key v) (msg : Bytes) (entropy : Field (width v)) (n : Nat) :
    c.signingTrace k msg entropy n =
      (request v (xCoord c.ops) c.ops.invN k.val (Nonce.hash v msg) (some entropy) n).2 := by
  rw [message_sign _ _ _ _ _ entropy n k.property, signingTrace, (message v msg).1]
  rw [Scalar.signStep_eq _ _ _ k.property.2 (Nat.mod_lt _ (Nat.lt_trans (by decide) c.scalar.1)) c.x_bound]
  rfl

/-- Key generation progresses on a finite accepting prefix. Signing
progresses on a separate finite prefix that returns a signature. -/
theorem generated (draws : List Nat) (k : Key v) (msg : Bytes)
    (entropy : Field (width v)) (n r s : Nat)
    (hit : sample (order v) (bits v) draws = some k.val)
    (signed : c.signingTrace k msg entropy n = .signed r s) :
    generate v draws = some k ∧ ∃ out,
      signBytes c.ops k msg (some entropy) n = some out ∧ out.toList = serialize v r s ∧
      ∀ fmt compressed, c.verify fmt (publicKey c.ops k compressed)
        (.message msg) (packet v fmt out.toList) := by
  rw [c.signingTrace_eq] at signed
  obtain ⟨out,ok,bytes⟩ := serialized c.ops k msg _ n r s _ rfl signed
  refine ⟨(Signing.generated c.ops draws k hit).1,out,ok,bytes,c.reencode k msg out.toList ?_⟩
  rw [c.checkRaw_eq]
  exact accepted _ _ _ _ _ _ ok

end Curve

def Verdict (v : Variant) : Prop :=
  ∀ {G : Type} (c : Curve v G) (fmt : Format) (key : Bytes) (i : Input v) (sig : Bytes),
    c.verify fmt key i sig ↔ c.accepts fmt key i sig

def RoundTrip (v : Variant) : Prop :=
  ∀ {G : Type} (c : Curve v G) (draws : List Nat) (k : Key v) (msg : Bytes)
    (entropy : Field (width v)) (n r s : Nat),
    sample (order v) (bits v) draws = some k.val →
    c.signingTrace k msg entropy n = .signed r s →
    generate v draws = some k ∧ ∃ out,
      signBytes c.ops k msg (some entropy) n = some out ∧ out.toList = serialize v r s ∧
      ∀ fmt compressed, c.verify fmt (publicKey c.ops k compressed)
        (.message msg) (packet v fmt out.toList)

theorem p384_verdict : Verdict .sha384 := fun c => c.verdict
theorem p521_verdict : Verdict .sha512 := fun c => c.verdict
theorem p384_roundtrip : RoundTrip .sha384 := fun c => c.generated
theorem p521_roundtrip : RoundTrip .sha512 := fun c => c.generated

end Ecdsa.Public

namespace Ecdsa.Trait
open LeanCrypto Adapters.Sha2 Nonce Signing Tables Public Conversion
set_option exponentiation.threshold 528

/-- The P-521 digest has 64 bytes, the scalar has 66 and the nonce
    modulus occupies all nine limbs. Every conversion fits its buffer. -/
theorem widths (v : Variant) :
    size v ≤ width v ∧ width v ≤ container v ∧ container v = 8 * Scalar.limbs v ∧
    256^width v ≤ Indexed.B^(Scalar.limbs v) ∧ order v < Indexed.B^(Scalar.limbs v) := by
  cases v <;> decide

def scalar (v : Variant) (d : Bytes) :=
  let raw := d.take (width v)
  let x := read raw
  let z := if raw.length * 8 - bits v = 0 then x else shr7 x (Scalar.limbs v)
  reduce (Scalar.limbs v) z (order v)

theorem scalar_eq (v : Variant) (d : Bytes) :
    scalar v d = digestScalar v d := by
  let raw := d.take (width v)
  have hx : BigEndian.decode raw < Indexed.B^(Scalar.limbs v) := by
    apply Nat.lt_of_lt_of_le (BigEndian.toNat_lt raw)
    apply Nat.le_trans _ (widths v).2.2.2.1
    apply Nat.pow_le_pow_right (by decide)
    simp only [raw, List.length_take]
    exact Nat.min_le_left _ _
  simp only [scalar, read_eq, digestScalar]
  rw [(truncation v d).2]
  split
  · next h =>
    have hv : v = .sha512 := by
      cases v
      · exact (absurd h.1 (by decide))
      · rfl
    subst v
    simp only [ite_eq_right (by decide : ¬ (7 : Nat) = 0), Scalar.limbs]
    apply reduce_eq
    · simp only [raw, Scalar.limbs] at hx
      rw [shift_loop _ _ hx]
      exact Nat.lt_of_le_of_lt (Nat.div_le_self _ _) hx
    · exact (widths .sha512).2.2.2.2
  · simp only [ite_true]
    exact reduce_eq _ _ _ hx (widths _).2.2.2.2

variable {v : Variant} {G : Type} (c : Curve v G)

/-- Apply the prehash trait to the parsed key and signature. No upper
    signing bound is imposed by the verification trait. -/
def verify (fmt : Format) (key d sig : Bytes) :=
  match unpack v fmt sig, c.parseKey key with
  | some bs, some q =>
    if d.isEmpty then false else
      c.native q (scalar v d) (read (bs.take (width v))) (read (bs.drop (width v)))
  | _, _ => false

theorem verdict (fmt : Format) (key d sig : Bytes) :
    verify c fmt key d sig ↔ d ≠ [] ∧
      ∃ bs, wellFormed v fmt sig bs ∧ ∃ q, c.keySpec key q ∧
        affineVerdict c.A (order v) c.g q (bits2int v d % order v)
          (decode (bs.take (width v))) (decode (bs.drop (width v))) := by
  simp only [verify, scalar_eq, (digest_scalar v d).1, read_eq, ← unpack_iff, ← c.parseKey_iff]
  cases h : unpack v fmt sig with
  | none => simp
  | some bs =>
    obtain ⟨⟨_,hr,hs⟩,_⟩ := (unpack_iff _ _ _ _).mp h
    cases c.parseKey key with
    | none => simp
    | some q =>
      have he := Nat.mod_lt (bits2int v d) (Nat.lt_trans (by decide) c.scalar.1)
      simp [c.native_iff q _ _ _ he hr hs]

theorem fixed_eq (fmt : Format) (key sig : Bytes) (d : Field (size v)) :
    verify c fmt key d.toList sig = c.verify fmt key (.prehash d) sig := by
  have ne : d.toList ≠ [] := by
    have h : 0 < size v := by cases v <;> decide
    intro eq
    have := congrArg List.length eq
    simp at this
    omega
  simp only [verify, Curve.verify, Public.digest, scalar_eq, read_eq, verifyInput]
  cases unpack v fmt sig <;> cases c.parseKey key <;> simp [ne]

/-- Use the actual scalar and order serialization widths at the generator
    boundary. Each finite attempt uses the indexed Montgomery sign step. -/
def sign (k : Key v) (d : Bytes) (rng : Option (Field (width v))) (n : Nat) :=
  Ecdsa.sign d.length rng.isSome <| match rng with
  | none => []
  | some entropy =>
    let gen := makeGenerator v (emit (width v) k.val) d entropy.toList (emit (container v) (order v))
    trace v (Scalar.signStep v (xCoord c.ops) k.val (scalar v d)) gen n

theorem sign_eq (k : Key v) (d : Bytes) (rng : Option (Field (width v))) (n : Nat) :
    sign c k d rng n = request v (xCoord c.ops) c.ops.invN k.val d rng n := by
  have he : digestScalar v d < order v := by
    rw [(digest_scalar v d).1]
    exact Nat.mod_lt _ (Nat.lt_trans (by decide) c.scalar.1)
  cases rng with
  | none => rfl
  | some entropy =>
    simp only [sign, request, emit_eq, scalar_eq, Scalar.signStep_eq _ _ _ k.property.2 he c.x_bound]
    rfl

theorem guards (k : Key v) (d : Bytes) (rng : Option (Field (width v))) (n : Nat) :
    ((d.length = 0 ∨ 2^32 ≤ 8*d.length) → sign c k d rng n = (0, .error)) ∧
    (0 < d.length ∧ d.length < 2^29 →
      (sign c k d rng n).1 = 1 ∧ sign c k d none n = (1, .error)) := by
  rw [sign_eq, sign_eq]
  exact Nonce.guards _ _ _ _ _ _ _

/-- A successful finite signing trace gives a signature accepted by the
    verification trait for the identical prehash, with either key encoding. -/
theorem accepted (k : Key v) (d : Bytes) (entropy : Field (width v)) (n r s : Nat)
    (ok : (sign c k d (some entropy) n).2 = .signed r s) (fmt : Format) (compressed : Bool) :
    verify c fmt (publicKey c.ops k compressed) d
      (packet v fmt (emit (width v) r ++ emit (width v) s)) := by
  have good : d ≠ [] ∧ d.length < 2^29 := by
    by_cases bad : d.length = 0 ∨ 2^32 ≤ 8*d.length
    · rw [(guards c k d (some entropy) n).1 bad] at ok
      contradiction
    · exact ⟨fun h => bad (Or.inl (by rw [h]; rfl)), by omega⟩
  rw [sign_eq, hedged _ _ _ _ _ _ _ k.property good.1 good.2] at ok
  obtain ⟨hr,hs,a,ha,hr'⟩ := witness c.ops k.val _ r s _ n ok
  obtain ⟨u,dr,ds⟩ := components v fmt r s hr hs
  rw [emit_eq, emit_eq]
  change verify c fmt _ d (packet v fmt (serialize v r s)) = true
  rw [verify, c.parse_public, u]
  simp only [read_eq, scalar_eq, (digest_scalar v d).1, List.isEmpty_iff, good.1,
    ite_false, decode] at dr ds ⊢
  rw [dr, ds, c.shared _ _ _ _ (Nat.mod_lt _ (Nat.lt_trans (by decide) c.scalar.1)) hr,
    projected c.ops _ _ _ _ hr.2, c.ops.joint _ _ (constructed c.ops k).1]
  unfold xCoord at ha
  rw [ha]
  simp [hr']

end Ecdsa.Trait

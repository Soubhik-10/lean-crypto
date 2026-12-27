import Ecdsa.Nonce
import Ecdsa.Sec1

namespace Ecdsa.Signing

open LeanCrypto Adapters.Sha2 Nonce
set_option exponentiation.threshold 528

def prime : Variant → Nat
  | .sha384 => Rust.P384.FIELD_PRIME
  | .sha512 => Rust.P521.FIELD_PRIME

def coeff : Variant → Nat
  | .sha384 => Rust.P384.CURVE_B
  | .sha512 => Rust.P521.CURVE_B

/-- Values after decoding the field representation. -/
structure Point where
  x : Nat
  y : Nat
  z : Nat

def affineWith {α : Type} (p : Nat) (inverse : Nat → Nat) (a : Point)
    (finish : Nat → Nat → Nat → α) : Option α :=
  let i := inverse a.z
  let ii := i*i % p
  let x := a.x*ii % p
  if a.z = 0 then none else some (finish x i ii)

def affine (p : Nat) (inv : Nat → Nat) (a : Point) :=
  affineWith p inv a fun x i ii => (x, (a.y*ii % p)*i % p)

def affineX (p : Nat) (inv : Nat → Nat) (a : Point) :=
  affineWith p inv a fun x _ _ => x

theorem projection (p : Nat) (inv : Nat → Nat) (a : Point) :
    affineX p inv a = (affine p inv a).map Prod.fst ∧
    (affineX p inv a = none ↔ a.z = 0) := by
  by_cases h : a.z = 0 <;> simp [affineX, affine, affineWith, h]

theorem coordinates (p : Nat) (inv : Nat → Nat) (a : Point) (nz : a.z ≠ 0) :
    affine p inv a = some (a.x * (inv a.z)^2 % p, a.y * (inv a.z)^3 % p) := by
  simp only [affine, affineWith, ite_eq_right nz, Nat.pow_succ, Nat.pow_zero, Nat.one_mul,
    Nat.mul_mod_mod, Nat.mod_mul_mod, Nat.mul_assoc]

/-- Algebraic interface to the point and field routines. The double-scalar
law specifies a group operation independently of any signature or verdict. -/
structure Ops (v : Variant) where
  gen : Nat → Point
  invF : Nat → Nat
  invN : Nat → Nat
  jointPoint : Nat × Nat → Nat → Nat → Point
  exactOrder : ∀ d, (gen d).z = 0 ↔ d % order v = 0
  curve : ∀ d x y, affine (prime v) invF (gen d) = some (x,y) → Wire.onCurve (prime v) (coeff v) x y
  joint : ∀ d q, affine (prime v) invF (gen d) = some q → ∀ u w,
    affineX (prime v) invF (jointPoint q u w) = affineX (prime v) invF (gen ((u+w*d) % order v))
  cancel : ∀ q u w x, affineX (prime v) invF (jointPoint q u w) = some x →
    ∀ y, y < prime v → ((jointPoint q u w).x = y * ((jointPoint q u w).z^2 % prime v) % prime v ↔ x = y)
  inverse : ∀ k, valid (order v) k → k * invN k % order v = 1
  field : Wire.PrimeFacts (prime v)

variable {v : Variant}

abbrev Key (v : Variant) := { d : Nat // valid (order v) d }

def pubPoint (o : Ops v) (k : Key v) : Nat × Nat :=
  (affine (prime v) o.invF (o.gen k.val)).getD (0,0)

theorem constructed (o : Ops v) (k : Key v) :
    affine (prime v) o.invF (o.gen k.val) = some (pubPoint o k) ∧
    Wire.onCurve (prime v) (coeff v) (pubPoint o k).1 (pubPoint o k).2 := by
  have nz : (o.gen k.val).z ≠ 0 := by
    rw [Ne, o.exactOrder, Nat.mod_eq_of_lt k.property.2]
    exact k.property.1
  have ok := coordinates (prime v) o.invF _ nz
  unfold pubPoint
  rw [ok]
  exact ⟨rfl, o.curve _ _ _ ok⟩

def imported (v : Variant) (bs : Bytes) : Option (Key v) :=
  if bs.length = width v then
    if h : decode bs ≠ 0 ∧ decode bs < order v then some ⟨decode bs,h⟩ else none
  else none

theorem import_iff (bs : Bytes) (k : Key v) :
    imported v bs = some k ↔ bs = encode k.val (width v) := by
  constructor
  · unfold imported
    split
    · rename_i h
      split
      · intro same
        cases same
        rw [← h]
        exact (BigEndian.bigEndian_toNat bs).symm
      · simp
    · simp
  · rintro rfl
    have lim := Nat.lt_of_lt_of_le (Nat.lt_trans k.property.2 (sizes v).2.1) (sizes v).2.2.1
    obtain ⟨len,eq⟩ := codec (width v) k.val lim
    unfold imported
    rw [ite_eq_left len, dite_eq_left (by rw [eq]; exact k.property)]
    exact congrArg some (Subtype.ext eq)

def masked (v : Variant) (b : UInt8) (tail : Bytes) :=
  decode ((b &&& ((255 : UInt8) >>> (width v * 8 - bits v).toUInt8)) :: tail)

theorem high_mask (v : Variant) (b : UInt8) (tail : Bytes) (h : tail.length+1 = width v) :
    masked v b tail = decode (b::tail) % 2^bits v := by
  have head (x : UInt8) : decode (x::tail) = 256^tail.length * x.toNat + decode tail := by
    unfold decode BigEndian.decode
    simp only [List.foldl_cons, Nat.mul_zero, Nat.zero_add]
    exact BigEndian.fold_bytes tail x.toNat
  have bound : decode tail < 256^tail.length := BigEndian.toNat_lt tail
  have hb := b.toNat_lt
  rw [masked, head, head]
  cases v
  · have len : tail.length = 47 := by change tail.length + 1 = 48 at h; omega
    have eq : ∀ x : UInt8, (x &&& ((255 : UInt8) >>> (width .sha384 * 8 - bits .sha384).toUInt8)) = x := by decide
    rw [eq, len]
    rw [len] at bound
    change _ = _ % 2^384
    omega
  · have len : tail.length = 65 := by change tail.length + 1 = 66 at h; omega
    have eq : ∀ x : UInt8, (x &&& ((255 : UInt8) >>> (width .sha512 * 8 - bits .sha512).toUInt8)).toNat = x.toNat % 2 := by decide
    rw [eq, len]
    rw [len] at bound
    change _ = _ % 2^521
    omega

/-- Each RNG call supplies exactly one complete, unmasked big-endian draw.
A finite prefix with an accepted candidate is the progress assumption. -/
def generate (v : Variant) (draws : List Nat) : Option (Key v) :=
  (sample (order v) (bits v) draws).attach.map fun d => ⟨d.val,(key_valid d.property).1⟩

theorem generated (o : Ops v) (draws : List Nat) (k : Key v)
    (hit : sample (order v) (bits v) draws = some k.val) :
    generate v draws = some k ∧
    affine (prime v) o.invF (o.gen k.val) = some (pubPoint o k) := by
  refine ⟨?_, (constructed o k).1⟩
  apply Option.map_injective (f := fun x : Key v => x.val) (fun _ _ => Subtype.ext)
  simpa [generate, Option.map_map, Function.comp_def] using hit

/-- Each full-width draw masks only the excess bits in its leading octet. -/
theorem draws (v : Variant) (xs : List (UInt8 × Bytes))
    (len : ∀ x ∈ xs, x.2.length + 1 = width v) :
    (xs.map fun x => masked v x.1 x.2).find? (fun d => d != 0 && decide (d < order v)) =
      sample (order v) (bits v) (xs.map fun x => decode (x.1::x.2)) := by
  unfold sample
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro x hx
  exact high_mask v x.1 x.2 (len x hx)

def publicKey (o : Ops v) (k : Key v) (compressed : Bool) :=
  Wire.toSec1 (width v) (pubPoint o k).1 (pubPoint o k).2 compressed

theorem key_codec (o : Ops v) (k : Key v) :
    Wire.fromSec1 (width v) (prime v) (coeff v) (publicKey o k false) = some (pubPoint o k) :=
  Wire.sec1_roundtrip o.field (by cases v <;> decide) _ (by cases v <;> decide)
    _ _ _ (constructed o k).2 false

def xCoord (o : Ops v) (k : Nat) := affineX (prime v) o.invF (o.gen k)

/-- Invert a successful finite trace, skipping both kinds of rejection.
The first affine failure is terminal by the definition of attempts. -/
theorem witness (o : Ops v) (d e r s : Nat) (g : Generator) (n : Nat)
    (ok : attempts (trace v (attempt v (xCoord o) o.invN d e) g n) = .signed r s) :
    valid (order v) r ∧ valid (order v) s ∧ verdict (order v) e r d (o.invN s) (xCoord o) := by
  induction n generalizing g with
  | zero => cases ok
  | succ n ih =>
    rw [trace, fill_next_k] at ok
    by_cases good : candidate v g ≠ 0 ∧ candidate v g < order v
    · rw [ite_eq_left good] at ok
      dsimp only [attempt] at ok
      cases hx : xCoord o (candidate v g) with
      | none => simp [hx, attempts] at ok
      | some a =>
        simp only [hx, Option.map_some, attempts] at ok
        split at ok
        · rename_i nonzero
          cases ok
          have pos : 0 < order v := Nat.zero_lt_of_lt good.2
          have sr : valid (order v) _ := ⟨nonzero.2, Nat.mod_lt _ pos⟩
          exact ⟨⟨nonzero.1, Nat.mod_lt _ pos⟩, sr,
            roundtrip _ good.2 hx rfl rfl (o.inverse _ good) (o.inverse _ sr)⟩
        · exact ih _ ok
    · rw [ite_eq_right good] at ok
      exact ih _ ok

def serialize (v : Variant) (r s : Nat) := encode r (width v) ++ encode s (width v)

def radix : Variant → Nat
  | .sha384 => (2^64)^Rust.P384.limbs
  | .sha512 => (2^64)^Rust.P521.limbs

def matchesX (v : Variant) (a : Point) (r : Nat) : Bool :=
  if a.z = 0 then false else
  let scaled := fun y => a.x = y * (a.z^2 % prime v) % prime v
  decide (scaled r ∨ (r + order v < radix v ∧ r + order v < prime v ∧ scaled (r + order v)))

theorem projected (o : Ops v) (q : Nat × Nat) (u w r : Nat) (hr : r < order v) :
    matchesX v (o.jointPoint q u w) r =
      match affineX (prime v) o.invF (o.jointPoint q u w) with
      | none => false
      | some a => a % order v == r := by
  let a := o.jointPoint q u w
  by_cases inf : a.z = 0
  · have h := (projection (prime v) o.invF a).2.mpr inf
    unfold a at inf h
    rw [h, matchesX, ite_eq_left inf]
  · have nz : (o.jointPoint q u w).z ≠ 0 := inf
    have h : affineX (prime v) o.invF (o.jointPoint q u w) =
        some (a.x * (o.invF a.z * o.invF a.z % prime v) % prime v) := by
      rw [affineX, affineWith]
      simp only [ite_eq_right nz]
      rfl
    have bound : 0 < prime v := by cases v <;> decide
    have ok := signature_x (Nat.mod_lt _ bound) hr (by cases v <;> decide)
      (show prime v < radix v by cases v <;> decide) _ (o.cancel q u w _ h) (by cases v <;> decide)
    rw [matchesX, ite_eq_right nz, h]
    apply Bool.eq_iff_iff.mpr
    simp only [decide_eq_true_eq, beq_iff_eq]
    exact ok

def checkRaw (o : Ops v) (key msg bs : Bytes) : Bool :=
  match Wire.fromSec1 (width v) (prime v) (coeff v) key, fromSlice (width v) (order v) bs with
  | some q, some raw =>
    let e := decode (Nonce.hash v msg) % order v
    let r := decode (raw.take (width v))
    let s := decode (raw.drop (width v))
    let i := o.invN s
    matchesX v (o.jointPoint q (e*i % order v) (r*i % order v)) r
  | _, _ => false

theorem raw_codec (o : Ops v) (k : Key v) (msg : Bytes) (r s : Nat)
    (rv : valid (order v) r) (sv : valid (order v) s)
    (ok : verdict (order v) (decode (Nonce.hash v msg) % order v) r k.val (o.invN s) (xCoord o)) :
    checkRaw o (publicKey o k false) msg (serialize v r s) = true := by
  have lim : order v ≤ 256^width v := Nat.le_trans (Nat.le_of_lt (sizes v).2.1) (sizes v).2.2.1
  obtain ⟨lr, dr⟩ := codec _ r (Nat.lt_of_lt_of_le rv.2 lim)
  obtain ⟨ls, ds⟩ := codec _ s (Nat.lt_of_lt_of_le sv.2 lim)
  have take := List.take_left (l₁ := encode r (width v)) (l₂ := encode s (width v))
  have drop := List.drop_left (l₁ := encode r (width v)) (l₂ := encode s (width v))
  rw [lr] at take drop
  have parsed : fromSlice (width v) (order v) (serialize v r s) = some (serialize v r s) := by
    rw [raw_accept, serialize, take, drop, dr, ds]
    exact ⟨⟨by rw [List.length_append, lr, ls, Nat.two_mul],rv,sv⟩,rfl⟩
  obtain ⟨a,ha,hr⟩ := ok
  rw [checkRaw, key_codec, parsed]
  simp only [serialize, take, drop, dr, ds, projected o _ _ _ r rv.2, o.joint _ _ (constructed o k).1]
  unfold xCoord at ha
  rw [ha]
  simp [hr]

/-- Observe only a finite prefix of the nonce source. A waiting prefix
asserts no returned signature. Entropy failure is a distinct handled error. -/
def signBytes (o : Ops v) (k : Key v) (msg : Bytes) (entropy : Option (Field (width v))) (n : Nat) :=
  match (request v (xCoord o) o.invN k.val (Nonce.hash v msg) entropy n).2 with
  | some (.signed r s) => parse (2*width v) (serialize v r s)
  | _ => none

/-- Every success of the nonce loop returns the ordered pair at the raw width.
Use the identical digest and entropy to compare the message and prehash paths. -/
theorem serialized (o : Ops v) (k : Key v) (msg : Bytes) (entropy : Option (Field (width v)))
    (n r s : Nat) (input : Bytes) (same : input = Nonce.hash v msg)
    (ok : (request v (xCoord o) o.invN k.val input entropy n).2 = some (.signed r s)) :
    ∃ out, signBytes o k msg entropy n = some out ∧ out.toList = serialize v r s := by
  subst input
  have len : (serialize v r s).length = 2 * width v := by
    simp [serialize, encode, BigEndian.encode, Nat.two_mul]
  have parsed : parse (2 * width v) (serialize v r s) = some
      (⟨(serialize v r s).toArray, by simp [len]⟩ : Field (2 * width v)) := by
    simp [parse, len]
  unfold signBytes
  rw [ok]
  exact ⟨_,parsed,(parse_iff.mp parsed).symm⟩

theorem accepted (o : Ops v) (k : Key v) (msg : Bytes) (entropy : Option (Field (width v)))
    (n : Nat) (out : Field (2*width v)) (ok : signBytes o k msg entropy n = some out) :
    checkRaw o (publicKey o k false) msg out.toList = true := by
  unfold signBytes at ok
  cases entropy with
  | none =>
    have ne : Nonce.hash v msg ≠ [] := by
      have sz := hash_size v msg
      intro e
      rw [e] at sz
      cases v <;> contradiction
    rw [(guards _ _ _ _ _ none _ ne).2.1] at ok
    cases ok
  | some ent =>
    rw [message_sign _ _ _ _ _ ent n k.property] at ok
    unfold expected at ok
    dsimp only at ok
    split at ok
    · rename_i r s h
      have eq := Option.some.inj h
      obtain ⟨rv,sv,good⟩ := witness o k.val _ r s _ n eq
      rw [← parse_iff.mp ok]
      exact raw_codec o k msg r s rv sv good
    · contradiction

def Agreement (v : Variant) : Prop :=
  ∀ (o : Ops v) (k : Key v) (msg : Bytes) (entropy : Option (Field (width v)))
    (n : Nat) (out : Field (2*width v)), signBytes o k msg entropy n = some out →
    checkRaw o (publicKey o k false) msg out.toList = true

theorem p384 : Agreement .sha384 := accepted
theorem p521 : Agreement .sha512 := accepted

end Ecdsa.Signing

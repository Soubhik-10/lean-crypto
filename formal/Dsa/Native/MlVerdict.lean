module

public import Dsa.Native.MlLink
public import Dsa.MlWrapper

@[expose] public section
namespace Dsa.Native.MlVerdict
open LeanCrypto Dsa.Ml Dsa.Ml.Wrapper

def Profile (p : MlParams) := p = Wrapper.MlDsa44 ∨ p = Wrapper.MlDsa65
variable {p : MlParams}

abbrev Coeff := Fin 8380417
abbrev Poly := Fin 256 → Coeff
def modulus (p : MlParams) := 8380416 / (2 * p.gamma2)
def width (p : MlParams) := Nat.log2 (modulus p - 1) + 1

/-- Decompose with the top interval wrapping to zero and low part reduced by q. -/
def split (p : MlParams) (x : Coeff) : Nat × Int :=
  let a := (x.val + p.gamma2 - 1) / (2 * p.gamma2)
  if a = modulus p then (0, (x.val : Int) - 8380417)
  else (a, (x.val : Int) - a * (2 * p.gamma2 : Int))

def machine (p : MlParams) (x : Coeff) : Nat × Int :=
  let qr := RustMl.divRem (2 * p.gamma2) (BitVec.ofNat 32 (x.val + p.gamma2 - 1))
  let wrap := qr.1.toNat = modulus p
  (if wrap then 0 else qr.1.toNat,
    (qr.2.toNat : Int) - (p.gamma2 - 1 : Int) - if wrap then 1 else 0)

theorem decompose (profile : Profile p) (x : Coeff) : machine p x = split p x := by
  have div : MlLink.DivisionCorrect p := by
    rcases profile with rfl | rfl
    · exact MlLink.divide44 _ rfl
    · exact MlLink.divide65 _ rfl
  have small : x.val + p.gamma2 - 1 < 2^24 := by
    have hg : p.gamma2 ≤ 261888 := by rcases profile with rfl | rfl <;> decide
    omega
  have eq : (BitVec.ofNat 32 (x.val + p.gamma2 - 1)).toNat = x.val + p.gamma2 - 1 :=
    Nat.mod_eq_of_lt (by omega)
  obtain ⟨a,b⟩ := div _ (eq ▸ small)
  rw [eq] at a b
  simp only [machine, split, a, b]
  by_cases wrap : (x.val + p.gamma2 - 1) / (2 * p.gamma2) = modulus p
  · simp only [wrap, ite_true, Prod.mk.injEq, true_and]
    rcases profile with rfl | rfl <;>
      simp [Wrapper.MlDsa44, Wrapper.MlDsa65, modulus] at wrap ⊢ <;> omega
  · simp only [ite_eq_right wrap, Prod.mk.injEq, true_and]
    rcases profile with rfl | rfl <;> simp [Wrapper.MlDsa44, Wrapper.MlDsa65] <;> omega

private theorem high_bound (profile : Profile p) (x : Coeff) : (split p x).1 < modulus p := by
  unfold split
  dsimp only
  split <;> rcases profile with rfl | rfl <;>
    simp [modulus, Wrapper.MlDsa44, Wrapper.MlDsa65] at * <;> omega

def useHint (p : MlParams) (x : Coeff) (hint : Bool) :=
  let (a,b) := split p x
  if !hint then a
  else if b > 0 then if a + 1 = modulus p then 0 else a + 1
  else if a = 0 then modulus p - 1 else a - 1

def corrected (p : MlParams) (x : Coeff) :=
  let (a,b) := machine p x
  if b > 0 then (a + 1) % modulus p else (a + modulus p - 1) % modulus p

theorem correction (profile : Profile p) (x : Coeff) :
    corrected p x = useHint p x true := by
  have lt := high_bound profile x
  simp only [corrected, decompose profile, useHint, Bool.not_true, Bool.false_eq_true, ite_false]
  have hm : 0 < modulus p := by omega
  by_cases h : (split p x).2 > 0
  · rw [ite_eq_left h, ite_eq_left h]
    split
    · rename_i eq; rw [eq, Nat.mod_self]
    · exact Nat.mod_eq_of_lt (by omega)
  · rw [ite_eq_right h, ite_eq_right h]
    by_cases z : (split p x).1 = 0
    · simp [z, Nat.mod_eq_of_lt (show modulus p - 1 < modulus p by omega)]
    · rw [ite_eq_right z, show (split p x).1 + modulus p - 1 =
        (split p x).1 - 1 + modulus p by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]

theorem fits (profile : Profile p) (x : Coeff) (h : Bool) :
    useHint p x h < 2^width p ∧ useHint p x h < 256 := by
  have hp : modulus p ≤ 2^width p ∧ modulus p ≤ 256 := by
    rcases profile with rfl | rfl <;> decide
  have bound := high_bound profile x
  suffices useHint p x h < modulus p by omega
  cases h with
  | false => exact bound
  | true =>
    rw [← correction profile]
    unfold corrected
    dsimp only
    split <;> exact Nat.mod_lt _ (by omega)

def update (p : MlParams) (x : Coeff) (j : UInt8) (row : Bytes) :=
  row.foldl (fun a i => if i = j then corrected p x else a) (machine p x).1

private theorem patch (p : MlParams) (x : Coeff) (j : UInt8) (row : Bytes) (a : Nat) :
    row.foldl (fun v i => if i = j then corrected p x else v) a =
      if j ∈ row then corrected p x else a := by
  induction row generalizing a with
  | nil => simp
  | cons i tail ih =>
    rw [List.foldl_cons, ih]
    by_cases h : i = j <;> simp [h, Ne.symm]

theorem hint (profile : Profile p) (x : Coeff) (j : UInt8) (row : Bytes) :
    update p x j row = useHint p x (decide (j ∈ row)) := by
  rw [update, patch, decompose profile, correction profile]
  by_cases h : j ∈ row
  · simp [h]
  · simp [h, useHint]

def rowBytes (p : MlParams) (xs : Poly) (row : Bytes) :=
  (pack (width p) (List.ofFn fun j => (update p (xs j) j.val.toUInt8 row).toUInt8.toNat)).map Nat.toUInt8

def bits (p : MlParams) (xs : Poly) (row : Bytes) :=
  List.ofFn fun j => useHint p (xs j) (decide (j.val.toUInt8 ∈ row))

def encode (p : MlParams) (highs : List Nat) :=
  (MlWire.digits 8 (32 * width p) (MlWire.value (width p) highs)).map Nat.toUInt8

theorem packed (profile : Profile p) (xs : Poly) (row : Bytes) :
    rowBytes p xs row = encode p (bits p xs row) := by
  have supported : Supported (width p) := by
    rcases profile with rfl | rfl <;> unfold Supported <;> decide
  have narrow (j : Fin 256) : (update p (xs j) j.val.toUInt8 row).toUInt8.toNat =
      useHint p (xs j) (decide (j.val.toUInt8 ∈ row)) := by
    rw [hint profile]
    exact Nat.mod_eq_of_lt (fits profile _ _).2
  simp only [rowBytes, narrow, encode, bits]
  apply congrArg (List.map Nat.toUInt8)
  apply pack_refines _ supported _ List.length_ofFn
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact (fits profile _ _).1

/-- A negacyclic product in Z_q[X]/(X^256 + 1). -/
def mul (a b : Poly) : Poly := fun i =>
  let c := ((List.finRange 256).map fun j =>
    let k : Fin 256 := ⟨(i.val + 256 - j.val) % 256, Nat.mod_lt _ (by decide)⟩
    let term := (a j).val * (b k).val
    if j ≤ i then (term : Int) else -(term : Int)).sum
  ⟨(c % 8380417).toNat, by omega⟩

def add (a b : Poly) : Poly := fun i => a i + b i
def sub (a b : Poly) : Poly := fun i => a i - b i
def pointwise (a b : Poly) : Poly := fun i => a i * b i

structure Ops (p : MlParams) where
  shake : Bytes → (n : Nat) → Field n
  matrix : Field p.publicBytes → Nat → Nat → Poly
  t1 : Field p.publicBytes → Nat → Poly
  challenge : Bytes → Nat → Poly
  ntt : Poly → Poly
  inv : Poly → Poly

structure Transform (op : Ops p) : Prop where
  inverse : ∀ a, op.inv (op.ntt a) = a
  zero : op.ntt (fun _ => 0) = (fun _ => 0)
  plus : ∀ a b, add (op.ntt a) (op.ntt b) = op.ntt (add a b)
  minus : ∀ a b, sub (op.ntt a) (op.ntt b) = op.ntt (sub a b)
  times : ∀ a b, pointwise (op.ntt a) (op.ntt b) = op.ntt (mul a b)

def dot (a z : Nat → Poly) (indices : List Nat) :=
  indices.foldl (fun r j => add r (mul (a j) (z j))) (fun _ => 0)

def product (op : Ops p) (a z : Nat → Poly) (indices : List Nat) :=
  indices.foldl (fun r j => add r (pointwise (op.ntt (a j)) (op.ntt (z j)))) (fun _ => 0)

theorem product_eq (op : Ops p) (law : Transform op) (a z : Nat → Poly) (indices : List Nat) :
    product op a z indices = op.ntt (dot a z indices) := by
  unfold product dot
  conv => lhs; rw [← law.zero]
  generalize (fun _ : Fin 256 => (0 : Coeff)) = x
  induction indices generalizing x with
  | nil => rfl
  | cons i rest ih => rw [List.foldl_cons, List.foldl_cons, law.times, law.plus, ih]

abbrev Key (p : MlParams) := Field p.publicBytes

def zVec (p : MlParams) (decode : Nat → List Int) (j : Nat) : Poly := fun i =>
  let z := if j < p.ell then (decode j)[i.val]?.getD 0 else 0
  ⟨(z % 8380417).toNat, by omega⟩

def scale (a : Poly) : Poly := fun i => a i * 8192

def challenge (op : Ops p) (raw : Bytes) := op.challenge (raw.take p.challengeBytes) p.tau

def approx (op : Ops p) (vk : Key p) (raw : Bytes) (i : Nat) : Poly :=
  let z := zVec p (response p raw)
  let c := op.ntt (challenge op raw)
  let az := product op (op.matrix vk i) z (List.range p.ell)
  op.inv (sub az (pointwise c (op.ntt (scale (op.t1 vk i)))))

def polynomial (op : Ops p) (vk : Key p) (raw : Bytes) (i : Nat) : Poly :=
  let z := zVec p (decodedResponse p raw)
  sub (dot (op.matrix vk i) z (List.range p.ell)) (mul (challenge op raw) (scale (op.t1 vk i)))

theorem row_product (profile : Profile p) (op : Ops p) (law : Transform op)
    (vk : Key p) (raw : Bytes) (len : raw.length = expected p) (i : Nat) :
    approx op vk raw i = polynomial op vk raw i := by
  have bits : p.gammaBits = 17 ∨ p.gammaBits = 19 := by
    rcases profile with rfl | rfl <;> decide
  have eq : zVec p (response p raw) = zVec p (decodedResponse p raw) := by
    funext j k
    unfold zVec
    by_cases hj : j < p.ell
    · simp only [response_refines p bits raw len j hj]
    · simp [hj]
  simp only [approx, polynomial, eq, product_eq op law, law.times, law.minus, law.inverse]

def hintRow (p : MlParams) (raw : Bytes) (i : Nat) : Bytes :=
  let (positions, counts) := hints p raw
  let rows := (MlHints.parseRows positions 0 counts).getD []
  rows[i]?.getD []

def highRow (op : Ops p) (vk : Key p) (raw : Bytes) (i : Nat) :=
  bits p (polynomial op vk raw i) (hintRow p raw i)

def mu (op : Ops p) (vk : Key p) (m : Bytes) :=
  op.shake ((op.shake vk.toList 64).toList ++ m) 64

def digest (op : Ops p) (vk : Key p) (m : Bytes) (high : Nat → List Nat) :=
  op.shake ((mu op vk m).toList ++ (List.range p.k).flatMap (fun i => encode p (high i))) p.challengeBytes

def nativeBytes (op : Ops p) (vk : Key p) (msg ctx raw : Bytes) :=
  let tr := op.shake vk.toList 64
  let rep := op.shake (preimage tr msg ctx ctx.length.toUInt8) 64
  let input := (List.range p.k).foldl (fun bs i =>
    bs ++ rowBytes p (approx op vk raw i) (hintRow p raw i)) rep.toList
  op.shake input p.challengeBytes

def tail (op : Ops p) (vk : Key p) (msg ctx raw : Bytes) :=
  (nativeBytes op vk msg ctx raw).toList == raw.take p.challengeBytes

private theorem absorb (op : Ops p) (vk : Key p) (raw : Bytes) (profile : Profile p)
    (law : Transform op) (len : raw.length = expected p) (rows : List Nat) (bs : Bytes) :
    rows.foldl (fun acc i => acc ++ rowBytes p (approx op vk raw i) (hintRow p raw i)) bs =
      bs ++ rows.flatMap (fun i => encode p (highRow op vk raw i)) := by
  induction rows generalizing bs with
  | nil => simp
  | cons i rest ih =>
    rw [List.foldl_cons, ih, row_product profile op law vk raw len, packed profile,
      List.flatMap_cons, List.append_assoc]
    rfl

theorem reconstruction (profile : Profile p) (op : Ops p) (law : Transform op)
    (vk : Key p) (msg ctx raw : Bytes) (len : raw.length = expected p) :
    nativeBytes op vk msg ctx raw = digest op vk (frame ctx msg) (highRow op vk raw) := by
  simp only [nativeBytes, message_frame, absorb op vk raw profile law len, digest, mu]

theorem compared (profile : Profile p) (op : Ops p) (vk : Key p) (msg ctx raw : Bytes)
    (len : raw.length = expected p) :
    (p.challengeBytes = 32 ∨ p.challengeBytes = 48) ∧
    (tail op vk msg ctx raw = true ↔ ∀ i < p.challengeBytes,
      (nativeBytes op vk msg ctx raw).toList[i]? = raw[i]?) := by
  have fit : p.challengeBytes ≤ raw.length := by rw [len, expected]; omega
  refine ⟨by rcases profile with rfl | rfl <;> decide, ?_⟩
  rw [tail, beq_iff_eq]
  constructor
  · intro eq i hi
    rw [eq, List.getElem?_take_of_lt hi]
  · intro h
    apply List.ext_getElem?
    intro i
    by_cases hi : i < p.challengeBytes
    · rw [List.getElem?_take_of_lt hi, h i hi]
    · rw [List.getElem?_eq_none (by simp; omega), List.getElem?_eq_none (by simp; omega)]

abbrev Signature (p : MlParams) := {x : Field (expected p) // admissible p x.toList = true}

def codec (p : MlParams) : Codec (Signature p) (expected p) where
  encode := Subtype.val
  decode x := if h : admissible p x.toList then some ⟨x,h⟩ else none
  roundtrip x := by simp [x.property]
  canonical := by
    intro v x h
    split at h
    · cases h; rfl
    · contradiction

def predicate (op : Ops p) (vk : Key p) (m raw : Bytes) :=
  (digest op vk m (highRow op vk raw)).toList = raw.take p.challengeBytes

abbrev Sign (p : MlParams) := Field 32 → Field 32 → Bytes → Except Unit (Signature p)
abbrev Generate (p : MlParams) := Field 32 → Key p

def params (op : Ops p) (gen : Generate p) (sign : Sign p) : Params p.publicBytes (expected p) where
  Secret := Field 32
  Key := Key p
  Signature := Signature p
  Error := Unit
  expand := id
  encode := id
  decode := id
  decode_encode := fun _ => rfl
  sigs := codec p
  backend := ⟨gen, sign (Vector.replicate 32 0), fun key m s =>
    (digest op key m (highRow op key s.val.toList)).toList == s.val.toList.take p.challengeBytes⟩
  randomized := sign
  badContext := ()
  badLength := ()

theorem layout (profile : Profile p) : Layout p p.publicBytes (expected p) (attempts p.ell) := by
  rcases profile with rfl | rfl
  · exact layout44.2
  · exact layout65.2

theorem contract (profile : Profile p) (op : Ops p) (law : Transform op)
    (gen : Generate p) (sign : Sign p) :
    VerifyContract (params op gen sign) p (tail op) := by
  constructor
  · intro raw
    rw [← admissible_iff p _ _ _ (layout profile) raw.toList (by simp)]
    simp only [params, codec]
    split <;> simp_all
  · intro key msg ctx raw s _ h
    have enc := (codec p).canonical h
    change s.val = raw at enc
    subst raw
    change Key p at key
    change Signature p at s
    unfold tail
    rw [reconstruction profile op law key msg ctx s.val.toList (by simp)]
    rfl

def fips (op : Ops p) (vk : Key p) (msg ctx raw : Bytes) : Prop :=
  ctx.length < 256 ∧ raw.length = expected p ∧ CanonicalSignature p raw ∧
    predicate op vk (frame ctx msg) raw

/-- Includes invalid context, arbitrary byte lengths, malformed hints and response norms.
    Neither the signer's correctness nor a successful signing premise is used. -/
theorem verdict (profile : Profile p) (op : Ops p) (law : Transform op)
    (gen : Generate p) (sign : Sign p) (vk : Key p) (msg ctx raw : Bytes) :
    verify (params op gen sign) p (tail op) (vk,vk) msg ctx raw = true ↔
      fips op vk msg ctx raw := by
  by_cases h : ctx.length < 256
  · by_cases len : raw.length = expected p
    · simp only [verify, h, len, ite_true, ne_eq, not_true_eq_false, ite_false,
        Bool.and_eq_true, tail, beq_iff_eq, reconstruction profile op law vk msg ctx raw len,
        admissible_iff p _ _ _ (layout profile) raw len, fips, predicate, true_and]
    · simp [verify, fips, len]
  · simp [verify, fips, h]

theorem verdict44 (op : Ops Wrapper.MlDsa44) (law : Transform op)
    (gen : Generate Wrapper.MlDsa44) (sign : Sign Wrapper.MlDsa44)
    (vk : Key Wrapper.MlDsa44) (msg ctx raw : Bytes) :
    verify (params op gen sign) Wrapper.MlDsa44 (tail op) (vk,vk) msg ctx raw = true ↔
      fips op vk msg ctx raw :=
  verdict (.inl rfl) op law gen sign vk msg ctx raw

theorem verdict65 (op : Ops Wrapper.MlDsa65) (law : Transform op)
    (gen : Generate Wrapper.MlDsa65) (sign : Sign Wrapper.MlDsa65)
    (vk : Key Wrapper.MlDsa65) (msg ctx raw : Bytes) :
    verify (params op gen sign) Wrapper.MlDsa65 (tail op) (vk,vk) msg ctx raw = true ↔
      fips op vk msg ctx raw :=
  verdict (.inr rfl) op law gen sign vk msg ctx raw

def Near (x y : Coeff) (bound : Nat) :=
  (x.val ≤ y.val + bound ∧ y.val ≤ x.val + bound) ∨
    x.val + 8380417 ≤ y.val + bound ∨ y.val + 8380417 ≤ x.val + bound

theorem stable (profile : Profile p) (x y : Coeff) (dist : Near x y p.beta)
    (low : (split p y).2.natAbs < p.gamma2 - p.beta) :
    (split p x).1 = (split p y).1 := by
  by_cases hx : (x.val + p.gamma2 - 1) / (2 * p.gamma2) = modulus p <;>
    by_cases hy : (y.val + p.gamma2 - 1) / (2 * p.gamma2) = modulus p <;>
    simp only [split, hx, hy, ite_true, ite_false] at low ⊢ <;>
    rcases profile with rfl | rfl <;>
    simp [Near, modulus, Wrapper.MlDsa44, Wrapper.MlDsa65] at * <;> omega

theorem corrected_high (profile : Profile p) (x y : Coeff) (dist : Near x y (p.gamma2 - 1)) :
    useHint p x (decide ((split p x).1 ≠ (split p y).1)) = (split p y).1 := by
  by_cases h : (split p x).1 = (split p y).1
  · simp [useHint, h]
  simp only [decide_eq_true h, useHint, Bool.not_true, Bool.false_eq_true, ite_false]
  by_cases hx : (x.val + p.gamma2 - 1) / (2 * p.gamma2) = modulus p <;>
    by_cases hy : (y.val + p.gamma2 - 1) / (2 * p.gamma2) = modulus p <;>
    simp only [split, hx, hy, ite_true, ite_false] at h ⊢ <;>
    rcases profile with rfl | rfl <;>
    simp [Near, modulus, Wrapper.MlDsa44, Wrapper.MlDsa65] at * <;>
    (repeat' first | omega | split)

def Small (x : Coeff) (b : Nat) := x.val ≤ b ∨ 8380417 ≤ x.val + b

theorem small_near (x d : Coeff) (n : Nat) (h : Small d n) :
    Near (x + d) x n ∧ Near x (x - d) n := by
  simp only [Near, Fin.val_add, Fin.val_sub]
  unfold Small at h
  omega

private theorem cancel (a b c d : Poly) :
    sub (add a b) (sub (add b c) d) = add (sub a c) d := by
  funext i
  apply Fin.ext
  simp only [add, sub, Fin.val_add, Fin.val_sub]
  omega

/-- Only ring identities, independent of any signing or verification decision. -/
structure Linear : Prop where
  plus : ∀ a b c, mul a (add b c) = add (mul a b) (mul a c)
  minus : ∀ a b c, mul a (sub b c) = sub (mul a b) (mul a c)
  swap : ∀ a b c, mul a (mul b c) = mul b (mul a c)
  zero : ∀ a, mul a (fun _ => 0) = (fun _ => 0)

private theorem interchange (a b c d : Poly) :
    add (add a b) (add c d) = add (add a c) (add b d) := by
  funext i
  apply Fin.ext
  simp only [add, Fin.val_add]
  omega

theorem linearity (law : Linear) (a y s z : Nat → Poly) (c : Poly)
    (is : List Nat) (hz : ∀ j ∈ is, z j = add (y j) (mul c (s j))) :
    dot a z is = add (dot a y is) (mul c (dot a s is)) := by
  have aux (xs : List Nat) (h : ∀ j ∈ xs, z j = add (y j) (mul c (s j))) (b d : Poly) :
      xs.foldl (fun r j => add r (mul (a j) (z j))) (add b (mul c d)) =
      add (xs.foldl (fun r j => add r (mul (a j) (y j))) b)
        (mul c (xs.foldl (fun r j => add r (mul (a j) (s j))) d)) := by
    induction xs generalizing b d with
    | nil => rfl
    | cons i xs ih =>
      simp only [List.foldl_cons, h i (by simp), law.plus]
      rw [law.swap (a i) c, interchange, ← law.plus, ih (fun j hj => h j (by simp [hj]))]
  have e := aux is hz (fun _ => 0) (fun _ => 0)
  rw [law.zero, show add (fun _ => 0) (fun _ => 0) = (fun _ => 0) from rfl] at e
  exact e

structure Generated (op : Ops p) (key : Key p) where
  s1 : Nat → Poly
  s2 : Nat → Poly
  t0 : Nat → Poly
  public_term : ∀ i < p.k, scale (op.t1 key i) =
    sub (add (dot (op.matrix key i) s1 (List.range p.ell)) (s2 i)) (t0 i)

def w (op : Ops p) (key : Key p) (y : Nat → Poly) (i : Nat) :=
  dot (op.matrix key i) y (List.range p.ell)

def residual (op : Ops p) (key : Key p) (g : Generated op key)
    (raw : Bytes) (y : Nat → Poly) (i : Nat) :=
  sub (w op key y i) (mul (challenge op raw) (g.s2 i))

def raised (op : Ops p) (key : Key p) (g : Generated op key)
    (raw : Bytes) (y : Nat → Poly) (i : Nat) :=
  add (residual op key g raw y i) (mul (challenge op raw) (g.t0 i))

/-- Successful signing supplies the decoded response and hint equations,
    the challenge of its own commitment, and the accepted coefficient bounds.
    There is no hypothesis about the verifier's reconstructed commitment. -/
structure Signed (op : Ops p) (key : Key p) (g : Generated op key)
    (m raw : Bytes) (y : Nat → Poly) : Prop where
  response : ∀ j < p.ell, zVec p (decodedResponse p raw) j =
    add (y j) (mul (challenge op raw) (g.s1 j))
  commitment : raw.take p.challengeBytes =
    (digest op key m (fun i => List.ofFn fun j => (split p (w op key y i j)).1)).toList
  bound : ∀ i < p.k, ∀ j, Small (mul (challenge op raw) (g.s2 i) j) p.beta
  low : ∀ i < p.k, ∀ j, (split p (residual op key g raw y i j)).2.natAbs < p.gamma2 - p.beta
  delta : ∀ i < p.k, ∀ j, Small (mul (challenge op raw) (g.t0 i) j) (p.gamma2 - 1)
  hints : ∀ i < p.k, ∀ j : Fin 256, j.val.toUInt8 ∈ hintRow p raw i ↔
    (split p (raised op key g raw y i j)).1 ≠ (split p (residual op key g raw y i j)).1

theorem recovery (profile : Profile p) (op : Ops p) (law : Linear) (key : Key p)
    (g : Generated op key) (m raw : Bytes) (y : Nat → Poly)
    (ok : Signed op key g m raw y) (i : Nat) (hi : i < p.k) :
    highRow op key raw i = List.ofFn fun j => (split p (w op key y i j)).1 := by
  have eq : polynomial op key raw i = raised op key g raw y i := by
    unfold polynomial
    dsimp only
    rw [linearity law _ y g.s1 _ (challenge op raw) _ (fun j hj => ok.response j (List.mem_range.mp hj)),
      g.public_term i hi, law.minus, law.plus, cancel]
    rfl
  unfold highRow bits
  rw [eq]
  apply congrArg List.ofFn
  funext j
  have a := small_near (w op key y i j) _ _ (ok.bound i hi j)
  have b := small_near (residual op key g raw y i j) _ _ (ok.delta i hi j)
  simp only [ok.hints i hi j]
  exact (corrected_high profile (raised op key g raw y i j) _ b.1).trans
    (stable profile _ _ a.2 (ok.low i hi j)).symm

theorem roundtrip (profile : Profile p) (op : Ops p) (law : Transform op) (linear : Linear)
    (gen : Generate p) (sign : Sign p) (seed r : Field 32) (msg ctx : Bytes)
    (valid : ctx.length < 256) (g : Generated op (gen seed))
    (s : Signature p) (success : sign r seed (frame ctx msg) = .ok s)
    (outputs : ∀ a, sign r seed (frame ctx msg) = .ok a →
      ∃ y, Signed op (gen seed) g (frame ctx msg) a.val.toList y) :
    verify (params op gen sign) p (tail op) (gen seed,gen seed) msg ctx s.val.toList = true := by
  have len := s.val.length_toList
  obtain ⟨y, ok⟩ := outputs s success
  apply (verdict profile op law gen sign _ _ _ _).mpr
  refine ⟨valid, len, (admissible_iff p _ _ _ (layout profile) _ len).mp s.property, ?_⟩
  unfold predicate
  rw [ok.commitment]
  have rows : (List.range p.k).flatMap (fun i => encode p (highRow op (gen seed) s.val.toList i)) =
      (List.range p.k).flatMap (fun i =>
        encode p (List.ofFn fun j => (split p (w op (gen seed) y i j)).1)) := by
    rw [List.flatMap_def, List.flatMap_def]
    apply congrArg List.flatten
    apply List.map_congr_left
    intro i hi
    exact congrArg (encode p) (recovery profile op linear _ g _ _ y ok i (List.mem_range.mp hi))
  simp only [digest, rows]

end Dsa.Native.MlVerdict

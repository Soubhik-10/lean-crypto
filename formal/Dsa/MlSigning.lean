module

public import Dsa.MlWrapper

@[expose] public section
namespace Dsa.Ml.Wrapper.Signing
open LeanCrypto Dsa.Native

variable {q : MlParams}

def Profile (q : MlParams) : Prop := q = MlDsa44 ∨ q = MlDsa65

abbrev Poly := Fin 256 → Int

structure Secret (q : MlParams) where
  key : Field 32
  publicKey : Field q.publicBytes
  s1 : Fin q.ell → Poly
  s2 : Fin q.k → Poly
  t0 : Fin q.k → Poly

def highBits (q : MlParams) := Nat.log2 (8380416 / (2*q.gamma2) - 1) + 1

/-- Deterministic primitives on a prepared key. The secret vectors and matrix
    are in the NTT domain. The hash returns exactly the requested width. -/
structure Primitives (q : MlParams) where
  hash : Bytes → (n : Nat) → Field n
  matrix : Field q.publicBytes → Fin q.k → Fin q.ell → Poly
  sampleMask : Field 64 → UInt16 → Nat → Poly
  challenge : Field q.challengeBytes → Nat → Poly
  ntt : Poly → Poly
  intt : Poly → Poly
  pointwise : Poly → Poly → Poly
  add : Poly → Poly → Poly
  sub : Poly → Poly → Poly
  center : Int → Int
  decompose : Int → Fin (2^highBits q) × Int

structure Trial (q : MlParams) where
  challenge : Field q.challengeBytes
  z : Fin q.ell → Poly
  low : Fin q.k → Poly
  delta : Fin q.k → Poly
  bits : Fin q.k → Fin 256 → Bool

def commitment (p : Primitives q) (key : Field q.publicBytes) (mask : Fin q.ell → Poly)
    (i : Fin q.k) : Poly :=
  p.intt ((List.finRange q.ell).foldl (fun acc j =>
    p.add acc (p.pointwise (p.matrix key i j) (p.ntt (mask j)))) (fun _ => 0))

def packHigh (p : Primitives q) (w : Poly) :=
  pack (highBits q) (List.ofFn fun j => (p.decompose (w j)).1.val)

theorem high_encoding (profile : Profile q) (p : Primitives q) (w : Poly) :
    packHigh p w = MlWire.digits 8 (32 * highBits q)
      (MlWire.value (highBits q) (List.ofFn fun j => (p.decompose (w j)).1.val)) := by
  have supported : Supported (highBits q) := by
    rcases profile with rfl | rfl <;> unfold Supported <;> decide
  apply pack_refines _ supported _ List.length_ofFn
  intro x hx
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
  exact (p.decompose (w j)).1.isLt

theorem nonce_exact (profile : Profile q) (i : Nat) (hi : i < attempts q.ell) (j : Fin q.ell) :
    (i * q.ell + j.val).toUInt16.toNat = i * q.ell + j.val := by
  have bounds : 0 < q.ell ∧ q.ell ≤ 65536 := by rcases profile with rfl | rfl <;> decide
  have fit := (nonce_budget q.ell bounds.1 bounds.2).1 i hi j.val j.isLt
  simp [Nat.mod_eq_of_lt fit]

def trial (p : Primitives q) (sk : Secret q) (key : Field q.publicBytes)
    (mu seed : Field 64) (i : Nat) : Trial q :=
  let mask := fun j : Fin q.ell => p.sampleMask seed (i * q.ell + j.val).toUInt16 (2^q.gammaBits)
  let w := commitment p key mask
  let high := (List.finRange q.k).flatMap fun row => packHigh p (w row)
  let challenge := p.hash (mu.toList ++ high.map Nat.toUInt8) q.challengeBytes
  let c := p.ntt (p.challenge challenge q.tau)
  let product := fun s => p.intt (p.pointwise c s)
  let z := fun j => p.add (mask j) (product (sk.s1 j))
  let r := fun j => p.sub (w j) (product (sk.s2 j))
  let d := fun j => product (sk.t0 j)
  { challenge
    z := fun j k => p.center (z j k)
    low := fun j k => (p.decompose (r j k)).2
    delta := fun j k => p.center (d j k)
    bits := fun j k => (p.decompose (r j k)).1 != (p.decompose ((r j k + d j k) % 8380417)).1 }

def positions (bits : Fin 256 → Bool) : Bytes :=
  ((List.finRange 256).filter bits).map (fun i => i.val.toUInt8)

def rows (t : Trial q) := List.ofFn fun j => positions (t.bits j)

def weight (t : Trial q) :=
  (List.ofFn fun j => (List.finRange 256).countP (t.bits j)).sum

theorem weight_eq (t : Trial q) : weight t = (rows t).flatten.length := by
  simp only [rows, weight, List.length_flatten, List.map_ofFn, Function.comp_def,
    positions, List.length_map, List.countP_eq_length_filter]

private theorem ordered (bits : Fin 256 → Bool) :
    (positions bits).Pairwise (fun a b => a.toNat < b.toNat) := by
  apply List.pairwise_map.mpr
  apply ((List.pairwise_lt_finRange 256).filter bits).imp
  intro i j h
  simpa [Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt j.isLt] using (show i.val < j.val from h)

def counts : Nat → List Bytes → Bytes
  | _, [] => []
  | n, xs :: rest => (n + xs.length).toUInt8 :: counts (n + xs.length) rest

private theorem counts_length (rs : List Bytes) (n : Nat) : (counts n rs).length = rs.length := by
  induction rs generalizing n <;> simp_all [counts]

private theorem written (rs : List Bytes) (pos : Bytes) (start : Nat)
    (small : pos.length < 256) (fits : start + rs.flatten.length ≤ pos.length)
    (content : pos.drop start = rs.flatten ++ List.replicate (pos.length - (start + rs.flatten.length)) 0)
    (sorted : ∀ r ∈ rs, r.Pairwise (fun a b => a.toNat < b.toNat)) :
    MlHints.Layout pos start (counts start rs) rs := by
  induction rs generalizing start with
  | nil =>
    apply MlHints.Layout.done
    simp [content]
  | cons r rs ih =>
    simp only [List.flatten_cons, List.length_append, ← Nat.add_assoc] at content fits
    have endPos : (start + r.length).toUInt8.toNat = start + r.length := by
      simp [Nat.mod_eq_of_lt (show start + r.length < 256 by omega)]
    have chunk : (pos.drop start).take ((start + r.length).toUInt8.toNat - start) = r := by
      rw [endPos, Nat.add_sub_cancel_left, content, List.append_assoc, List.take_left]
    have tail : pos.drop (start + r.length) =
        rs.flatten ++ List.replicate (pos.length - (start + r.length + rs.flatten.length)) 0 := by
      rw [← List.drop_drop, content, List.append_assoc, List.drop_left]
    have next := ih (start + r.length) fits tail (fun row h => sorted row (by simp [h]))
    have result := MlHints.Layout.row (count := (start + r.length).toUInt8) (start := start)
      (by omega) (by omega : (start + r.length).toUInt8.toNat ≤ pos.length)
      (chunk.symm ▸ sorted r (by simp)) (by rw [endPos]; exact next)
    rw [chunk] at result
    exact result

def padded (t : Trial q) : Bytes :=
  (rows t).flatten ++ List.replicate (q.omega - (rows t).flatten.length) 0

theorem canonical (profile : Profile q) (t : Trial q) (fit : weight t ≤ q.omega) :
    (padded t).length = q.omega ∧ (counts 0 (rows t)).length = q.k ∧
      MlHints.parseRows (padded t) 0 (counts 0 (rows t)) = some (rows t) := by
  have small : q.omega < 256 := by rcases profile with rfl | rfl <;> decide
  rw [weight_eq] at fit
  have len : (padded t).length = q.omega := by simp only [padded, List.length_append, List.length_replicate, Nat.add_sub_of_le fit]
  refine ⟨len, by simp [counts_length, rows], MlHints.parse_iff.mpr ?_⟩
  apply written _ _ _ (by omega) (by omega) (by rw [len]; simp [padded])
  intro row h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
  exact ordered _

def coefficients {n : Nat} (v : Fin n → Poly) := (List.ofFn fun i => List.ofFn (v i)).flatten

def reject (t : Trial q) : Bool :=
  rejectTrial q (coefficients t.z) (coefficients t.low) (coefficients t.delta) (weight t)

def valid (t : Trial q) : Bool :=
  (coefficients t.z).all (fun x => decide (x.natAbs < 2^q.gammaBits - q.beta)) &&
  (coefficients t.low).all (fun x => decide (x.natAbs < q.gamma2 - q.beta)) &&
  (coefficients t.delta).all (fun x => decide (x.natAbs < q.gamma2)) &&
  decide ((rows t).flatten.length ≤ q.omega)

/-- The three norm comparisons reject equality. The weight comparison accepts it. -/
theorem boundaries (x b : Nat) :
    (rejectNorm x b = true ↔ b ≤ x) ∧ (rejectWeight x b = true ↔ b < x) := by
  simp [rejectNorm, rejectWeight]

theorem accumulated (bad : Bool) (xs : List Int) (b : Nat) :
    accumulate bad xs b = false ↔ bad = false ∧ ∀ x ∈ xs, x.natAbs < b := by
  induction xs generalizing bad with
  | nil => simp [accumulate]
  | cons x xs ih =>
    change accumulate (bad || rejectNorm x.natAbs b) xs b = false ↔ _
    simp [ih, rejectNorm, and_assoc]

theorem tests (t : Trial q) : reject t = false ↔ valid t = true := by
  rw [reject, rejectTrial]
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq]
  split
  next bad =>
    constructor
    · intro h; contradiction
    · intro h
      exact bad.symm.trans ((accumulated _ _ _).mpr
        ⟨(accumulated _ _ _).mpr ⟨rfl, h.1.1.1⟩, h.1.1.2⟩)
  next _ =>
    simp only [Bool.or_eq_false_iff, accumulated, true_and, rejectWeight, decide_eq_false_iff_not,
      weight_eq, Nat.not_lt]

def responseRows (t : Trial q) :=
  List.ofFn fun i => List.ofFn fun j => (((2^q.gammaBits : Nat) : Int) - t.z i j).toNat

def serialize (t : Trial q) (packRow : List Nat → List Nat) : Bytes :=
  t.challenge.toList ++ ((responseRows t).flatMap packRow).map Nat.toUInt8 ++
    padded t ++ counts 0 (rows t)

def mathematical (q : MlParams) (xs : List Nat) :=
  MlWire.digits 8 (32 * (q.gammaBits + 1)) (MlWire.value (q.gammaBits + 1) xs)

theorem writer (profile : Profile q) (t : Trial q) (ok : valid t = true) :
    serialize t (pack (q.gammaBits + 1)) = serialize t (mathematical q) ∧
    (serialize t (mathematical q)).length = expected q ∧
    (let bytes := serialize t (mathematical q)
     MlHints.parseRows (hints q bytes).1 0 (hints q bytes).2 = some (rows t)) := by
  simp only [valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  obtain ⟨hp, hc, layout⟩ := canonical profile t (by rw [weight_eq]; exact ok.2)
  have width : Supported (q.gammaBits + 1) := by
    rcases profile with rfl | rfl <;> unfold Supported <;> decide
  constructor
  · unfold serialize
    have eq : (responseRows t).flatMap (pack (q.gammaBits + 1)) =
        (responseRows t).flatMap (mathematical q) := by
      rw [List.flatMap_def, List.flatMap_def]
      apply congrArg List.flatten
      apply List.map_congr_left
      intro row mem
      obtain ⟨i, rfl⟩ := List.mem_ofFn.mp mem
      apply pack_refines _ width _ (List.length_ofFn)
      intro x hx
      obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hx
      have bound := ok.1.1.1 (t.z i j) (List.mem_flatten.mpr
        ⟨_, List.mem_ofFn.mpr ⟨i, rfl⟩, List.mem_ofFn.mpr ⟨j, rfl⟩⟩)
      rw [Nat.pow_succ]
      omega
    rw [eq]
  · have size (xs : List (List Nat)) :
        (xs.flatMap (mathematical q)).length = xs.length * responseWidth q := by
      induction xs with
      | nil => simp
      | cons row rest ih =>
        simp only [List.flatMap_cons, List.length_append, ih, List.length_cons, Nat.succ_mul]
        unfold mathematical responseWidth
        rw [MlWire.digits_length]
        omega
    let payload := t.challenge.toList ++ ((responseRows t).flatMap (mathematical q)).map Nat.toUInt8
    have prefixLen : payload.length = q.challengeBytes + q.ell * responseWidth q := by
      simp only [payload, List.length_append, Vector.length_toList, List.length_map, size]
      simp only [responseRows, List.length_ofFn]
    have tail : hints q (serialize t (mathematical q)) = (padded t, counts 0 (rows t)) := by
      unfold hints
      change let suffix := ((payload ++ padded t) ++ counts 0 (rows t)).drop _
             (suffix.take q.omega, suffix.drop q.omega) = _
      simp only [List.append_assoc, ← prefixLen, List.drop_left, ← hp, List.take_left]
    constructor
    · change ((payload ++ padded t) ++ counts 0 (rows t)).length = _
      rw [List.length_append, List.length_append, hp, hc, prefixLen, expected]
    · simp only [tail, layout]

def loop (f : Nat → Trial q) :=
  signLoop (fun i => reject (f i)) (fun i => serialize (f i) (pack (q.gammaBits + 1)))

def selected (f : Nat → Trial q) (is : List Nat) := is.find? fun i => valid (f i)

/-- On success the index is the least admissible one, including index zero. -/
theorem first (f : Nat → Trial q) (n i : Nat) :
    selected f (List.range n) = some i ↔
      i < n ∧ valid (f i) = true ∧ ∀ j < i, valid (f j) = false := by
  simp only [selected, List.find?_eq_some_iff_getElem, List.length_range, List.getElem_range,
    Bool.not_eq_true']
  constructor
  · rintro ⟨ok, j, hj, rfl, prev⟩
    exact ⟨hj, ok, fun k hk => prev k hk⟩
  · rintro ⟨hi, ok, prev⟩
    exact ⟨ok, i, hi, rfl, prev⟩

theorem loop_eq (f : Nat → Trial q) (out : Bytes) (is : List Nat) :
    loop f out is =
      match selected f is with
      | none => (.error (), out)
      | some i => (.ok (), serialize (f i) (pack (q.gammaBits + 1))) := by
  unfold loop
  induction is with
  | nil => rfl
  | cons i is ih =>
    by_cases ok : valid (f i) = true
    · simp [signLoop, selected, (tests (f i)).mpr ok, ok]
    · have h : reject (f i) = true := by
        cases eq : reject (f i) with
        | false => exact (ok ((tests _).mp eq)).elim
        | true => rfl
      simp [signLoop, selected, h, ok, ih]

theorem exhaustion (f : Nat → Trial q) (out : Bytes) (n : Nat) :
    loop f out (List.range n) = (.error (), out) ↔ ∀ i < n, valid (f i) = false := by
  rw [loop_eq]
  have none : selected f (List.range n) = none ↔ ∀ i < n, valid (f i) = false := by
    simp [selected, List.find?_eq_none]
  rw [← none]
  cases selected f (List.range n) <;> simp

theorem last (f : Nat → Trial q) (out : Bytes) (n : Nat)
    (prior : ∀ i < n, valid (f i) = false) :
    loop f out (List.range (n+1)) =
      if valid (f n) then (.ok (), serialize (f n) (pack (q.gammaBits + 1))) else (.error (), out) := by
  split
  next ok => rw [loop_eq, (first f _ n).mpr ⟨by omega, ok, prior⟩]
  next bad =>
    apply (exhaustion _ _ _).mpr
    intro i hi
    by_cases h : i = n
    · subst i; simpa using bad
    · exact prior _ (by omega)

theorem last_profiles :
    attempts MlDsa44.ell = 16383 + 1 ∧ 16383 * MlDsa44.ell + MlDsa44.ell - 1 = 65535 ∧
    attempts MlDsa65.ell = 13106 + 1 ∧ 13106 * MlDsa65.ell + MlDsa65.ell - 1 = 65534 := by
  decide

/-- The specification searches independently of the accumulator and writer. -/
def reference (profile : Profile q) (f : Nat → Trial q) : Except Unit (Field (expected q)) :=
  match h : selected f (List.range (attempts q.ell)) with
  | none => .error ()
  | some i =>
    let ok := List.find?_some h
    .ok ⟨(serialize (f i) (mathematical q)).toArray, by
      rw [List.size_toArray]; exact (writer profile (f i) ok).2.1⟩

theorem refinement (profile : Profile q) (f : Nat → Trial q) (out : Bytes) :
    loop f out (List.range (attempts q.ell)) =
      match reference profile f with
      | .error () => (.error (), out)
      | .ok bytes => (.ok (), bytes.toList) := by
  rw [loop_eq]
  generalize h : reference profile f = result
  unfold reference at h
  split at h
  next e => subst result; rw [e]
  next i e =>
    subst result
    have ok := List.find?_some e
    simp [e, (writer profile (f i) ok).1, Vector.toList]

def inputs (p : Primitives q) (sk : Secret q) (key : Field q.publicBytes) (m : Bytes) (r : Field 32) :=
  let mu := p.hash ((p.hash key.toList 64).toList ++ m) 64
  let seed := p.hash (sk.key.toList ++ r.toList ++ mu.toList) 64
  trial p sk key mu seed

def specification (profile : Profile q) (p : Primitives q) (r : Field 32) (sk : Secret q) (m : Bytes) :=
  reference profile (inputs p sk sk.publicKey m r)

/-- The interface uses already encoded signatures. Expansion and verification
    do not participate in the signing proof and can be chosen independently. -/
def params (profile : Profile q) (p : Primitives q)
    (expand : Field 32 → Secret q) (verify : Field q.publicBytes → Bytes → Field (expected q) → Bool) :
    Params q.publicBytes (expected q) where
  Secret := Secret q
  Key := Field q.publicBytes
  Signature := Field (expected q)
  Error := Unit
  expand := expand
  encode := id
  decode := id
  decode_encode := fun _ => rfl
  sigs := Codec.field _
  backend := ⟨Secret.publicKey, specification profile p (Vector.replicate 32 0), verify⟩
  randomized := specification profile p
  badContext := ()
  badLength := ()

def native (p : Primitives q) (sk : Secret q) (key : Field q.publicBytes) (msg ctx : Bytes)
    (r : Field 32) (out : Bytes) : Except Unit Unit × Bytes :=
  if ctx.length < 256 then
    let mu := p.hash (preimage (p.hash key.toList 64) msg ctx ctx.length.toUInt8) 64
    let seed := p.hash (maskInput sk.key r mu) 64
    loop (trial p sk key mu seed) out (List.range (attempts q.ell))
  else (.error (), out)

theorem contract (profile : Profile q) (p : Primitives q) (expand : Field 32 → Secret q)
    (verify : Field q.publicBytes → Bytes → Field (expected q) → Bool) :
    SignContract (params profile p expand verify) (native p) := by
  have result (sk : Secret q) (msg ctx : Bytes) (r : Field 32) (out : Bytes) (h : ctx.length < 256) :
      native p sk sk.publicKey msg ctx r out =
        store (params profile p expand verify) out
          ((hedged (params profile p expand verify) r).signBytes (Codec.field _) sk (frame ctx msg)) := by
    rw [native, ite_eq_left h, message_frame]
    change loop (inputs p sk sk.publicKey (frame ctx msg) r) out _ = _
    rw [refinement profile]
    simp only [Backend.signBytes, hedged, params, specification]
    cases reference profile (inputs p sk sk.publicKey (frame ctx msg) r) <;> rfl
  constructor
  · intro sk msg ctx out h _
    exact result sk msg ctx _ out h
  · intro sk msg ctx r out h _
    exact result sk msg ctx r out h

end Dsa.Ml.Wrapper.Signing

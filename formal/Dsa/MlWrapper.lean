module

public import Dsa.MlPacking

@[expose] public section
namespace Dsa.Ml.Wrapper
open LeanCrypto Dsa.Native

/-- The native size computation uses the extracted challenge length, gamma1
    exponent, response count, hint capacity and row count. -/
def Layout (q : MlParams) (pk sig attemptsCount : Nat) : Prop :=
  q.publicBytes = pk ∧ 32 + 320 * q.k = pk ∧ expected q = sig ∧
  0 < q.ell ∧ q.ell < 256 ∧ q.k < 256 ∧ attempts q.ell = attemptsCount ∧
  256 * (q.gammaBits + 1) < 2^32 ∧ sig < 2^32 ∧
  (q.gammaBits = 17 ∨ q.gammaBits = 19) ∧ 0 < 2^q.gammaBits - q.beta

theorem layout44 : MlDsa44SignatureBytes = 2420 ∧ Layout MlDsa44 1312 2420 16384 := by
  unfold Layout
  decide

theorem layout65 : MlDsa65SignatureBytes = 3309 ∧ Layout MlDsa65 1952 3309 13107 := by
  unfold Layout
  decide

/-- A reached iterator position reserves an entire vector of 16-bit
    nonces. One more full attempt would go past the end of the range. -/
theorem nonce_budget (ell : Nat) (h : 0 < ell) (hmax : ell ≤ 65536) :
    (∀ i < attempts ell, ∀ j < ell, i * ell + j < 65536) ∧
      65536 < attempts ell * ell + ell := by
  unfold attempts
  constructor
  · intro i hi j hj
    have bound := (Nat.le_div_iff_mul_le h).mp (Nat.le_of_lt_succ hi)
    omega
  · have bound := (Nat.div_lt_iff_lt_mul h).mp (Nat.lt_succ_self ((65535 + 1 - ell) / ell))
    simp only [Nat.succ_eq_add_one] at bound
    omega

/-- Contents of the four input slices passed to the native message XOF. -/
theorem message_frame (tr : Field 64) (msg ctx : Bytes) :
    preimage tr msg ctx ctx.length.toUInt8 = tr.toList ++ frame ctx msg := by
  simp [preimage, frame, List.append_assoc]

variable {pk sig : Nat} (p : Params pk sig)

def cached (sk : p.Secret) : Prepared p :=
  (sk, p.encode (p.backend.publicKey sk), p.backend.publicKey sk)

/-- Expansion and prepared-key construction are still a native contract.
    Neither borrowing nor cloning changes the key that import reconstructs. -/
theorem prepared (expand : Field 32 → Prepared p)
    (construct : ∀ seed, expand seed = cached p (p.expand seed)) (seed : Field 32) :
    let sk := fromSeed p expand seed
    sk.1 = Ml.fromSeed p seed ∧ borrowed p sk = cloned p sk ∧
      p.decode (asRef p (cloned p sk)) = sk.2.2 ∧
      tryFrom p (asRef p (borrowed p sk)).toList = .ok (cloned p sk) := by
  simp [fromSeed, construct, cached, borrowed, cloned, asRef, Ml.fromSeed, tryFrom,
    parse_exact, p.decode_encode]

theorem import_refines (bytes : Bytes) :
    tryFrom p bytes = (Ml.tryFrom p bytes).map (fun vk => (vk.encoded,vk.key)) := by
  unfold tryFrom Ml.tryFrom
  cases parse pk bytes <;> rfl

theorem exact_import (bytes : Bytes) (vk : Public p) :
    tryFrom p bytes = .ok vk ↔ bytes = (asRef p vk).toList ∧ p.decode vk.1 = vk.2 := by
  rcases vk with ⟨encoded,key⟩
  simp only [asRef,tryFrom]
  constructor
  · split
    · intro h; contradiction
    next h =>
      intro eq
      cases eq
      exact ⟨parse_iff.mp h,rfl⟩
  · rintro ⟨rfl,rfl⟩
    rw [parse_exact]

/-- The wrapper makes no call into the signer or RNG on either invalid
    input. These equalities hold for every implementation of the signer. -/
theorem rejected (sign : NativeSign p) (sk : Prepared p) (msg ctx out : Bytes)
    (fill : Option (Field 32)) (failed : p.Error)
    (bad : 255 < ctx.length ∨ out.length ≠ sig) :
    let e := if 255 < ctx.length then p.badContext else p.badLength
    deterministic p sign sk msg ctx out = (.error e,out) ∧
      randomized p sign sk msg ctx fill failed out = (0,.error e,out) := by
  by_cases h : 255 < ctx.length
  · simp [deterministic,randomized,h]
  · simp [deterministic,randomized,h,bad.resolve_left h]

theorem rng_failure (sign : NativeSign p) (sk : Prepared p) (msg ctx out : Bytes)
    (failed : p.Error) (ok : ctx.length < 256) (len : out.length = sig) :
    randomized p sign sk msg ctx none failed out = (32,.error failed,out) := by
  simp [randomized,len,show ¬ctx.length > 255 by omega]

theorem forwarded (sign : NativeSign p) (sk : Prepared p) (msg ctx out : Bytes)
    (r : Field 32) (failed : p.Error) (ok : ctx.length < 256) (len : out.length = sig) :
    deterministic p sign sk msg ctx out =
        sign sk.1 sk.2.2 msg ctx (Vector.replicate 32 0) out ∧
      randomized p sign sk msg ctx (some r) failed out =
        (32,sign sk.1 sk.2.2 msg ctx r out) := by
  simp [deterministic,randomized,len,show ¬ctx.length > 255 by omega]

def store (out : Bytes) : Except p.Error (Field sig) → Write p
  | .ok raw => (.ok (),raw.toList)
  | .error e => (.error e,out)

/-- Only the effects of a valid native call are assumed. The native
    implementation must preserve the caller's bytes on every returned error. -/
structure SignContract (sign : NativeSign p) : Prop where
  zero : ∀ sk msg ctx out, ctx.length < 256 → out.length = sig →
    sign sk (p.backend.publicKey sk) msg ctx (Vector.replicate 32 0) out =
      store p out (p.backend.signBytes p.sigs sk (frame ctx msg))
  supplied : ∀ sk msg ctx r out, ctx.length < 256 → out.length = sig →
    sign sk (p.backend.publicKey sk) msg ctx r out =
      store p out ((hedged p r).signBytes p.sigs sk (frame ctx msg))

variable {sign : NativeSign p} (hs : SignContract p sign)

include hs in
theorem deterministic_into (sk : p.Secret) (msg ctx out : Bytes) (len : out.length = sig) :
    deterministic p sign (cached p sk) msg ctx out = store p out (signWithContext p sk msg ctx) := by
  by_cases h : ctx.length < 256
  · rw [(forwarded p sign _ msg ctx out (Vector.replicate 32 0) p.badContext h len).1,
      signWithContext,ite_eq_left h]
    exact hs.zero _ _ _ _ h len
  · simp [deterministic,signWithContext,store,h,show ctx.length > 255 by omega]

def draw (failed : p.Error) : Option (Field 32) → Except p.Error (Field 32)
  | some r => .ok r
  | none => .error failed

include hs in
theorem randomized_into (sk : p.Secret) (msg ctx out : Bytes) (fill : Option (Field 32))
    (failed : p.Error) (len : out.length = sig) :
    randomized p sign (cached p sk) msg ctx fill failed out =
      (if ctx.length < 256 then 32 else 0,
        store p out (signRandomized p sk msg ctx (draw p failed fill))) := by
  by_cases h : ctx.length < 256
  · rw [ite_eq_left h,signRandomized.eq_def,ite_eq_left h]
    cases fill with
    | none => exact rng_failure p _ _ _ _ _ _ h len
    | some r =>
      rw [(forwarded p sign _ msg ctx out r failed h len).2]
      exact congrArg (Prod.mk 32) (hs.supplied _ _ _ _ _ h len)
  · simp [randomized,signRandomized,store,h,show ctx.length > 255 by omega]

include hs in
theorem owned_refines (sk : p.Secret) (msg ctx : Bytes) (fill : Option (Field 32))
    (failed : p.Error) :
    owned p (deterministic p sign (cached p sk) msg ctx) =
        (signWithContext p sk msg ctx).map Vector.toList ∧
      owned p (fun out => (randomized p sign (cached p sk) msg ctx fill failed out).2) =
        (signRandomized p sk msg ctx (draw p failed fill)).map Vector.toList := by
  have len : (List.replicate sig (0 : UInt8)).length = sig := by simp
  dsimp only [owned]
  rw [deterministic_into p hs _ _ _ _ len,randomized_into p hs _ _ _ _ _ _ len]
  constructor
  · cases signWithContext p sk msg ctx <;> rfl
  · cases signRandomized p sk msg ctx (draw p failed fill) <;> rfl

variable {q : MlParams} {tail : p.Key → Bytes → Bytes → Bytes → Bool}

/-- The native context and width checks reject independently of the
    remaining verification code, including when the decoder is total. -/
theorem verify_rejects (q : MlParams) (tail : p.Key → Bytes → Bytes → Bytes → Bool)
    (vk : Public p) (msg ctx raw : Bytes)
    (bad : 256 ≤ ctx.length ∨ raw.length ≠ expected q) :
    verify p q tail vk msg ctx raw = false := by
  rcases bad with bad | bad
  · simp [verify,Nat.not_lt.mpr bad]
  · simp [verify,bad]

def decodedResponse (q : MlParams) (raw : Bytes) (i : Nat) :=
  let bytes := (raw.drop (q.challengeBytes + i * responseWidth q)).take (responseWidth q)
  (MlWire.digits (q.gammaBits + 1) 256 (MlWire.value 8 (bytes.map UInt8.toNat))).map
    fun (w : Nat) => ((2^q.gammaBits : Nat) : Int) - w

/-- Each complete response chunk reaches the native subtraction as 256
    low-bit digits, including for arbitrary malformed signature contents. -/
theorem response_refines (q : MlParams) (width : q.gammaBits = 17 ∨ q.gammaBits = 19)
    (raw : Bytes) (len : raw.length = expected q) (i : Nat) (hi : i < q.ell) :
    response q raw i = decodedResponse q raw i := by
  let bytes := (raw.drop (q.challengeBytes + i * responseWidth q)).take (responseWidth q)
  have size : (bytes.map UInt8.toNat).length = 32 * (q.gammaBits + 1) := by
    have room := Nat.mul_le_mul_right (responseWidth q) hi
    rw [Nat.succ_mul] at room
    have span : responseWidth q = 32 * (q.gammaBits + 1) := by unfold responseWidth; omega
    simp only [List.length_map,bytes,List.length_take,List.length_drop,len,expected]
    omega
  have valid : Supported (q.gammaBits + 1) := by unfold Supported; omega
  have fit : ∀ x ∈ bytes.map UInt8.toNat, x < 256 := by
    intro x hx
    obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
    exact u.toBitVec.isLt
  exact congrArg (List.map (fun (w : Nat) => ((2^q.gammaBits : Nat) : Int) - w))
    (unpack_refines _ valid _ size fit)

theorem response_fits (q : MlParams) (width : q.gammaBits = 17 ∨ q.gammaBits = 19)
    (raw : Bytes) (len : raw.length = expected q) (i : Nat) (hi : i < q.ell)
    (z : Int) (mem : z ∈ response q raw i) : -(2^31) < z ∧ z < 2^31 := by
  rw [response_refines q width raw len i hi, decodedResponse] at mem
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp mem
  have lim := digit_bound _ _ _ _ hw
  rw [Nat.pow_succ,Nat.mul_comm] at lim
  have range := MlWire.response_decode _ _ lim
  have size : 2^q.gammaBits ≤ 524288 := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : q.gammaBits ≤ 19)
  omega

/-- The signature codec specification uses mathematical digits, ordered
    hint rows, zero padding and pointwise norm bounds. -/
def CanonicalSignature (q : MlParams) (raw : Bytes) : Prop :=
  (∃ rows, MlHints.Layout (hints q raw).1 0 (hints q raw).2 rows) ∧
    ∀ i < q.ell, ∀ z ∈ decodedResponse q raw i, z.natAbs < 2^q.gammaBits - q.beta

theorem admissible_iff (q : MlParams) (pk sig tries : Nat) (layout : Layout q pk sig tries)
    (raw : Bytes) (len : raw.length = sig) :
    admissible q raw = true ↔ CanonicalSignature q raw := by
  obtain ⟨_,_,width,_,_,_,_,_,_,bits,positive⟩ := layout
  simp only [admissible, CanonicalSignature, Bool.and_eq_true, Option.isSome_iff_exists,
    MlHints.parse_iff, List.all_eq_true, List.mem_range, decide_eq_true_eq]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro i
  apply forall_congr'
  intro hi
  rw [response_refines q bits raw (len.trans width.symm) i hi, MlWire.norm_check _ _ positive]

/-- For an exact-width signature the remaining verification code must
    implement the codec and verification operations of the family model. -/
structure VerifyContract (q : MlParams) (check : p.Key → Bytes → Bytes → Bytes → Bool) : Prop where
  codec : ∀ raw : Field sig, (p.sigs.decode raw).isSome = true ↔ CanonicalSignature q raw.toList
  finish : ∀ key msg ctx (raw : Field sig) s, ctx.length < 256 → p.sigs.decode raw = some s →
    check key msg ctx raw.toList = p.backend.verify key (frame ctx msg) s

variable {tries : Nat} (layout : Layout q pk sig tries) (hv : VerifyContract p q tail)

include layout hv in
theorem verify_refines (vk : VerifyingKey p) (msg ctx raw : Bytes) :
    verify p q tail (vk.encoded,vk.key) msg ctx raw = verifyWithContext p vk msg ctx raw := by
  have width := layout.2.2.1
  by_cases h : ctx.length < 256
  · cases parseRaw : parse sig raw with
    | none =>
      have len : raw.length ≠ sig := by
        intro hlen
        simp [parse,hlen] at parseRaw
      rw [Ml.wrong_length p vk msg ctx len]
      exact verify_rejects p _ _ _ _ _ _ (.inr (by rwa [width]))
    | some field =>
      rw [parse_iff.mp parseRaw]
      have hc : (p.sigs.decode field).isSome = admissible q field.toList := by
        apply Bool.eq_iff_iff.mpr
        exact (hv.codec field).trans (admissible_iff q pk sig tries layout _ (by simp)).symm
      cases hd : p.sigs.decode field with
      | none =>
        rw [hd] at hc
        simp [verify,width,h,← hc,verifyWithContext,Codec.read,parse_exact,hd]
      | some s =>
        rw [hd] at hc
        simp [verify,width,h,← hc,verifyWithContext,Codec.read,parse_exact,hd,
          hv.finish vk.key msg ctx field s h hd]
  · cases dec : p.sigs.read raw <;> simp [verify,h,verifyWithContext,dec]

include hs layout hv in
theorem generated_roundtrip (expand : Field 32 → Prepared p)
    (construct : ∀ seed, expand seed = cached p (p.expand seed))
    (correct : p.backend.Correct) (hedge : ∀ r, (hedged p r).Correct)
    (seed : Field 32) (msg ctx raw : Bytes) (fill : Option (Field 32)) (failed : p.Error) :
    let sk := fromSeed p expand seed
    let vk := cloned p sk
    tryFrom p (asRef p vk).toList = .ok vk ∧
      ((owned p (deterministic p sign sk msg ctx) = .ok raw ∨
       owned p (fun out => (randomized p sign sk msg ctx fill failed out).2) = .ok raw) →
      verify p q tail vk msg ctx raw = true) := by
  intro sk vk
  have keys := prepared p expand construct seed
  refine ⟨keys.2.2.2,?_⟩
  have skEq : sk = cached p (p.expand seed) := construct seed
  intro success
  have signed := owned_refines p hs (p.expand seed) msg ctx fill failed
  have keyEq : vk = ((verifyingKey p (p.expand seed)).encoded,(verifyingKey p (p.expand seed)).key) := by
    unfold vk
    rw [skEq]
    rfl
  rw [keyEq,verify_refines p layout hv]
  rcases success with det | rnd
  · rw [skEq,signed.1] at det
    cases ho : signWithContext p (p.expand seed) msg ctx with
    | error e => rw [ho] at det; contradiction
    | ok enc =>
      rw [ho] at det
      cases det
      exact signed_verifies p correct ho
  · rw [skEq,signed.2] at rnd
    cases ho : signRandomized p (p.expand seed) msg ctx (draw p failed fill) with
    | error e => rw [ho] at rnd; contradiction
    | ok enc =>
      rw [ho] at rnd
      cases rnd
      exact randomized_verifies p hedge ho

theorem hint_widths (q : MlParams) (raw : Bytes) (len : raw.length = expected q) :
    (hints q raw).1.length = q.omega ∧ (hints q raw).2.length = q.k := by
  simp only [hints,List.length_take,List.length_drop,len,expected]
  omega

/-- These rejection results hold without a correctness assumption for
    the digest, NTT or final challenge comparison. -/
theorem invalid_hints (q : MlParams) (tail : p.Key → Bytes → Bytes → Bytes → Bool)
    (vk : Public p) (msg ctx raw : Bytes)
    (bad : ¬ ∃ rows, MlHints.Layout (hints q raw).1 0 (hints q raw).2 rows) :
    verify p q tail vk msg ctx raw = false := by
  have reject : MlHints.parseRows (hints q raw).1 0 (hints q raw).2 = none := by
    cases h : MlHints.parseRows (hints q raw).1 0 (hints q raw).2 with
    | none => rfl
    | some rows => exact False.elim (bad ⟨rows,MlHints.parse_iff.mp h⟩)
  simp [verify,admissible,reject]

theorem invalid_norm (q : MlParams) (tail : p.Key → Bytes → Bytes → Bytes → Bool)
    (vk : Public p) (msg ctx raw : Bytes)
    (positive : 0 < 2^q.gammaBits - q.beta) (i : Nat) (hi : i < q.ell)
    (z : Int) (mem : z ∈ response q raw i) (bad : 2^q.gammaBits - q.beta ≤ z.natAbs) :
    verify p q tail vk msg ctx raw = false := by
  have reject : admissible q raw = false := by
    apply Bool.eq_false_iff.mpr
    intro accept
    simp only [admissible,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at accept
    have bound := accept.2 _ (List.mem_range.mpr hi)
    exact Nat.not_lt.mpr bad ((MlWire.norm_check _ _ positive).mp bound z mem)
  simp [verify,reject]

theorem seed_split (q : MlParams) (seed : Field 32) (xof : Bytes → Field 128) :
    let bytes := xof (seedInput q seed)
    let fields := splitSeed bytes
    fields.1.length = 32 ∧ fields.2.1.length = 64 ∧ fields.2.2.length = 32 ∧
    fields.1 ++ (fields.2.1 ++ fields.2.2) = bytes.toList := by
  intro bytes fields
  dsimp only [fields, splitSeed]
  rw [List.take_append_drop, List.take_append_drop]
  simp

theorem rounding_words (x : Nat) (h : x < 8380417) :
    high x = (x + 4095) / 8192 ∧ scaled (high x) = high x * 8192 := by
  let n := BitVec.ofNat 32 x + (1#32 <<< 12)
  have add : n.toNat = x + 4096 := by
    unfold n
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega : x < 2^32)]
    change (x + 4096) % 2^32 = _
    exact Nat.mod_eq_of_lt (by omega)
  have sub : (n - 1#32).toNat = x + 4095 := by
    have ge : 1#32 ≤ n := by rw [BitVec.le_def, add]; change 1 ≤ _; omega
    rw [BitVec.toNat_sub_of_le ge, add]
    change x + 4096 - 1 = _
    omega
  have positive : (n - 1#32).msb = false :=
    BitVec.msb_eq_false_iff_two_mul_lt.mpr (by rw [sub]; omega)
  have hi : high x = (x + 4095) / 8192 := by
    unfold high
    rw [BitVec.toNat_sshiftRight_of_msb_false positive, sub, Nat.shiftRight_eq_div_pow]
  refine ⟨hi, ?_⟩
  unfold scaled
  rw [BitVec.toNat_shiftLeft, Nat.shiftLeft_eq, BitVec.toNat_ofNat,
    Nat.mod_eq_of_lt (by omega : high x < 2^32)]
  exact Nat.mod_eq_of_lt (by omega)

theorem power2round (x : Nat) (h : x < 8380417) :
    high x < 2^10 ∧ x + 2^12 < 2^31 ∧ scaled (high x) < 2^31 ∧
    -4096 < ((x : Int) - (scaled (high x) : Int)) ∧ ((x : Int) - (scaled (high x) : Int)) ≤ 4096 := by
  obtain ⟨hi,shift⟩ := rounding_words x h
  omega

/-- Given one canonical polynomial, the matched Power2Round and public-key
    import callbacks agree via the grouped codec, including the scaled values. -/
theorem prepared_row (xs : List Nat) (len : xs.length = 256) (valid : ∀ x ∈ xs, x < 8380417) :
    let stream := pack 10 (xs.map high)
    stream.length = 320 ∧ (∀ x ∈ stream, x < 256) ∧ (unpack 10 stream).map scaled =
      xs.map (fun x => scaled (high x)) := by
  have fit : ∀ v ∈ xs.map high, v < 2^10 := by
    intro v hv
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hv
    exact (power2round _ (valid _ hx)).1
  obtain ⟨size,bytes,read⟩ := packed_polynomial 10 (by unfold Supported; decide) _ (by simpa) fit
  intro stream
  refine ⟨size, bytes, ?_⟩
  simp [stream, read, List.map_map, Function.comp_def]

/-- Products after inverse NTT and addition of s2 are the remaining
    arithmetic boundary for consistency of the public key. -/
def CanonicalRows (rows : List (List Nat)) : Prop :=
  ∀ xs ∈ rows, xs.length = 256 ∧ ∀ x ∈ xs, x < 8380417

private theorem read_encoded_rows (ntt : List Nat → List Nat) (rows : List (List Nat))
    (valid : CanonicalRows rows) :
    (encodedRows rows).length = 320 * rows.length ∧ (∀ b ∈ encodedRows rows, b < 256) ∧
      readRows ntt rows.length (encodedRows rows) = scaledRows ntt rows := by
  induction rows with
  | nil => simp [encodedRows, readRows, scaledRows]
  | cons xs rows ih =>
    obtain ⟨len,fit⟩ := valid xs (by simp)
    obtain ⟨size,bytes,read⟩ := prepared_row xs len fit
    obtain ⟨rest,restBytes,restRead⟩ := ih (fun x h => valid x (by simp [h]))
    have step : encodedRows (xs :: rows) = pack 10 (xs.map high) ++ encodedRows rows := by
      simp [encodedRows]
    rw [step, List.length_append, size, rest, List.length_cons, Nat.mul_succ]
    refine ⟨Nat.add_comm _ _, ?_, ?_⟩
    · intro b hb
      exact (List.mem_append.mp hb).elim (bytes _) (restBytes _)
    rw [readRows, List.take_append, List.drop_append, size, Nat.sub_self, List.take_zero,
      List.drop_zero, List.append_nil, List.take_of_length_le (Nat.le_of_eq size),
      List.drop_eq_nil_of_le (Nat.le_of_eq size), List.nil_append, read, restRead]
    rfl

/-- Reimporting the complete native encoding preserves all three prepared
    fields. Only determinism of NTT, matrix generation and XOF is used. -/
theorem prepared_public {M H : Type} (matrix : List Nat → M) (xof : List Nat → H)
    (ntt : List Nat → List Nat) (q : MlParams) (pk sig tries : Nat)
    (layout : Layout q pk sig tries) (seed : Field 32) (expand : Bytes → Field 128)
    (rows : List (List Nat)) (count : rows.length = q.k) (valid : CanonicalRows rows) :
    let rho := (splitSeed (expand (seedInput q seed))).1
    let output := encodePublic matrix xof ntt (rho.map UInt8.toNat) rows
    output.1.length = pk ∧ (∀ b ∈ output.1, b < 256) ∧
      decodePublic matrix xof ntt q.k output.1 = output.2 := by
  intro rho
  have width := layout.2.1
  obtain ⟨len,bytes,read⟩ := read_encoded_rows ntt rows valid
  have size : (rho.map UInt8.toNat).length = 32 := by
    rw [List.length_map]
    exact (seed_split q seed expand).1
  rw [count] at len read
  dsimp only [encodePublic, decodePublic]
  refine ⟨by rw [List.length_append, size, len, width], ?_, ?_⟩
  · intro b hb
    rcases List.mem_append.mp hb with left | right
    · obtain ⟨u,_,rfl⟩ := List.mem_map.mp left
      exact u.toBitVec.isLt
    · exact bytes _ right
  rw [List.take_append, List.drop_append, size,
    Nat.sub_self, List.take_zero, List.drop_zero, List.append_nil,
    List.take_of_length_le (Nat.le_of_eq size), List.drop_eq_nil_of_le (Nat.le_of_eq size),
    List.nil_append, read]

end Dsa.Ml.Wrapper

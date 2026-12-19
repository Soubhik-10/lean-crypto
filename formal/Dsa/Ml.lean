module

public import LeanCrypto.Signature

@[expose] public section
namespace Dsa.Ml
open LeanCrypto

/-- Trusted RustCrypto interface for one ML-DSA parameter set. The two sign
primitives receive the framed message, including its mode and context. Seed
expansion, the deterministic mode's zero randomizer, the hash and primitive
operations are opaque. Key decoding is total at the exact public-key width,
whereas signature decoding also checks content. The codec laws, framing,
context checks and RNG behavior model library contracts, not proofs of the
dependency. Backend correctness is a separate hypothesis. -/
structure Params (pk sig : Nat) where
  Secret : Type
  Key : Type
  Signature : Type
  Error : Type
  expand : Field 32 → Secret
  encode : Key → Field pk
  decode : Field pk → Key
  decode_encode : ∀ k, decode (encode k) = k
  sigs : Codec Signature sig
  backend : Backend Secret Key Bytes Signature Error
  randomized : Field 32 → Secret → Bytes → Except Error Signature
  badContext : Error
  badLength : Error

variable {pk sig : Nat} (p : Params pk sig)

/-- The decoded key always agrees with the cached raw bytes. -/
structure VerifyingKey where
  encoded : Field pk
  key : p.Key
  coherent : p.decode encoded = key

def fromSeed (seed : Field 32) : p.Secret := p.expand seed

def verifyingKey (sk : p.Secret) : VerifyingKey p :=
  let k := p.backend.publicKey sk
  ⟨p.encode k, k, p.decode_encode k⟩

def tryFrom (xs : Bytes) : Except p.Error (VerifyingKey p) :=
  match parse pk xs with
  | none => .error p.badLength
  | some raw => .ok ⟨raw, p.decode raw, rfl⟩

def asRef (vk : VerifyingKey p) : Field pk := vk.encoded

theorem key_wrong_length {xs : Bytes} (h : xs.length ≠ pk) :
    tryFrom p xs = .error p.badLength := by
  rw [tryFrom, parse_wrong_length h]

/-- No content-based dispatch, even for a raw key resembling a DER header. -/
theorem import_exact (xs : Bytes) (vk : VerifyingKey p) :
    tryFrom p xs = .ok vk ↔ xs = (asRef p vk).toList := by
  obtain ⟨v, k, hk⟩ := vk
  subst k
  simp only [tryFrom, asRef]
  constructor
  · split
    · intro h
      contradiction
    · next raw h =>
      intro heq
      cases heq
      exact parse_iff.mp h
  · rintro rfl
    rw [parse_exact]

theorem prepared_import (seed : Field 32) :
    tryFrom p (p.encode (p.backend.publicKey (p.expand seed))).toList =
      .ok (verifyingKey p (fromSeed p seed)) :=
  (import_exact p _ _).mpr rfl

/-- The context bound and pure-mode framing are provided by RustCrypto.
The adapter preserves the error or encodes the returned signature. -/
def signWithContext (sk : p.Secret) (msg ctx : Bytes) : Except p.Error (Field sig) :=
  if ctx.length < 256 then p.backend.signBytes p.sigs sk (frame ctx msg)
  else .error p.badContext

/-- The hedged variant shares the public key, framing, codec and verifier. -/
def hedged (rnd : Field 32) : Backend p.Secret p.Key Bytes p.Signature p.Error :=
  { p.backend with sign := p.randomized rnd }

/-- `rng` denotes the result of requesting 32 bytes after checking the context,
with a generation failure already mapped to the backend's error type. -/
def signRandomized (sk : p.Secret) (msg ctx : Bytes) (rng : Except p.Error (Field 32)) :
    Except p.Error (Field sig) :=
  if ctx.length < 256 then
    match rng with
    | .error e => .error e
    | .ok rnd => (hedged p rnd).signBytes p.sigs sk (frame ctx msg)
  else .error p.badContext

/-- The adapter decodes before calling the context-aware verifier. -/
def verifyWithContext (vk : VerifyingKey p) (msg ctx raw : Bytes) : Bool :=
  (p.sigs.read raw).any fun s =>
    ctx.length < 256 && p.backend.verify vk.key (frame ctx msg) s

theorem malformed (vk : VerifyingKey p) (msg ctx : Bytes) {raw : Bytes}
    (h : p.sigs.read raw = none) : verifyWithContext p vk msg ctx raw = false := by
  rw [verifyWithContext, h]
  rfl

theorem decode_failure (vk : VerifyingKey p) (msg ctx : Bytes) {raw : Field sig}
    (h : p.sigs.decode raw = none) : verifyWithContext p vk msg ctx raw.toList = false := by
  apply malformed
  simp [Codec.read, parse_exact, h]

theorem wrong_length (vk : VerifyingKey p) (msg ctx : Bytes) {raw : Bytes}
    (h : raw.length ≠ sig) : verifyWithContext p vk msg ctx raw = false :=
  malformed p vk msg ctx (p.sigs.wrong_length h)

theorem context_limit (sk : p.Secret) (vk : VerifyingKey p) (msg ctx raw : Bytes)
    (rng : Except p.Error (Field 32)) (h : 256 ≤ ctx.length) :
    signWithContext p sk msg ctx = .error p.badContext ∧
    signRandomized p sk msg ctx rng = .error p.badContext ∧
    verifyWithContext p vk msg ctx raw = false := by
  cases hs : p.sigs.read raw <;>
    simp [signWithContext, signRandomized, verifyWithContext, hs, Nat.not_lt.mpr h]

theorem sign_failure (sk : p.Secret) (msg ctx : Bytes) (h : ctx.length < 256)
    {e : p.Error} (err : p.backend.sign sk (frame ctx msg) = .error e) :
    signWithContext p sk msg ctx = .error e := by
  rw [signWithContext, ite_eq_left h, p.backend.failure p.sigs err]

theorem rng_failure (sk : p.Secret) (msg ctx : Bytes) (h : ctx.length < 256) (e : p.Error) :
    signRandomized p sk msg ctx (.error e) = .error e := by
  simp [signRandomized, h]

theorem randomized_failure (sk : p.Secret) (msg ctx : Bytes) (h : ctx.length < 256)
    (rnd : Field 32) {e : p.Error} (err : p.randomized rnd sk (frame ctx msg) = .error e) :
    signRandomized p sk msg ctx (.ok rnd) = .error e := by
  rw [signRandomized, ite_eq_left h]
  exact (hedged p rnd).failure p.sigs err

private theorem encoded_ok (b : Backend p.Secret p.Key Bytes p.Signature p.Error)
    (sk : p.Secret) (m : Bytes) (raw : Field sig) :
    b.signBytes p.sigs sk m = .ok raw ↔
      ∃ s, b.sign sk m = .ok s ∧ p.sigs.encode s = raw := by
  unfold Backend.signBytes
  cases b.sign sk m <;> simp [Except.map]

theorem signed_iff (sk : p.Secret) (msg ctx : Bytes) (raw : Field sig) :
    signWithContext p sk msg ctx = .ok raw ↔
      ctx.length < 256 ∧ ∃ s, p.backend.sign sk (frame ctx msg) = .ok s ∧
        p.sigs.encode s = raw := by
  by_cases h : ctx.length < 256 <;> simp [signWithContext, h, encoded_ok]

theorem randomized_iff (sk : p.Secret) (msg ctx : Bytes)
    (rng : Except p.Error (Field 32)) (raw : Field sig) :
    signRandomized p sk msg ctx rng = .ok raw ↔
      ctx.length < 256 ∧ ∃ rnd s, rng = .ok rnd ∧
        p.randomized rnd sk (frame ctx msg) = .ok s ∧ p.sigs.encode s = raw := by
  cases rng <;> by_cases h : ctx.length < 256 <;>
    simp [signRandomized, h, encoded_ok, hedged]

theorem verify_valid (vk : VerifyingKey p) (msg ctx raw : Bytes) (h : ctx.length < 256) :
    verifyWithContext p vk msg ctx raw =
      p.backend.verifyBytes p.sigs vk.key (frame ctx msg) raw := by
  simp [verifyWithContext, Backend.verifyBytes, h]

/-- For an imported key, both the original bytes and the exact pure-mode
message determine the delegated operation. -/
theorem verify_imported (vk : VerifyingKey p) (key : Field pk) (msg ctx : Bytes)
    (s : p.Signature) (hk : tryFrom p key.toList = .ok vk) (h : ctx.length < 256) :
    verifyWithContext p vk msg ctx (p.sigs.encode s).toList =
      p.backend.verify (p.decode key) (0 :: ctx.length.toUInt8 :: (ctx ++ msg)) s := by
  have eq := (import_exact p _ _).mp hk
  have parsed := parse_iff.mpr eq
  rw [parse_exact] at parsed
  rw [verify_valid p _ _ _ _ h, p.backend.verify_encoded, Option.some.inj parsed]
  rw [asRef, vk.coherent, frame]

theorem signed_verifies (correct : p.backend.Correct) {sk : p.Secret} {msg ctx : Bytes}
    {raw : Field sig} (ok : signWithContext p sk msg ctx = .ok raw) :
    verifyWithContext p (verifyingKey p sk) msg ctx raw.toList = true := by
  unfold signWithContext at ok
  split at ok
  · next h =>
    rw [verify_valid p _ _ _ _ h]
    exact p.backend.roundtrip p.sigs correct ok
  · contradiction

theorem randomized_verifies (correct : ∀ rnd, (hedged p rnd).Correct)
    {sk : p.Secret} {msg ctx : Bytes} {rng : Except p.Error (Field 32)} {raw : Field sig}
    (ok : signRandomized p sk msg ctx rng = .ok raw) :
    verifyWithContext p (verifyingKey p sk) msg ctx raw.toList = true := by
  unfold signRandomized at ok
  split at ok
  · next h =>
    rw [verify_valid p _ _ _ _ h]
    cases rng with
    | error => contradiction
    | ok rnd => exact (hedged p rnd).roundtrip p.sigs (correct rnd) ok
  · contradiction

/- Call-level model of the local control flow, written by hand. Each
   `contract` below specifies only a dependency call, before local error
   mapping, signature encoding or rejection. The field conversions for
   `from_seed`, `verifying_key` and `as_ref` are already modeled directly above.
   Derived Debug delegates field formatting to RustCrypto, so redaction
   depends on that formatter and is not a property of the adapter alone. -/

theorem try_from_refines {E : Type} (array : Bytes → Except E (Field pk))
    (contract : ∀ xs, (array xs).toOption = parse pk xs) (xs : Bytes) :
    (match array xs with
     | .error _ => .error p.badLength
     | .ok v => .ok ⟨v, p.decode v, rfl⟩) = tryFrom p xs := by
  rw [tryFrom, ← contract xs]
  cases array xs <;> rfl

/-- Both wrappers propagate `?` before calling `encode` on success. -/
def finishSign (result : Except p.Error p.Signature) : Except p.Error (Field sig) :=
  match result with
  | .error e => .error e
  | .ok s => .ok (p.sigs.encode s)

theorem sign_refines (sign : p.Secret → Bytes → Bytes → Except p.Error p.Signature)
    (contract : ∀ sk msg ctx, sign sk msg ctx =
      if ctx.length < 256 then p.backend.sign sk (frame ctx msg) else .error p.badContext)
    (sk : p.Secret) (msg ctx : Bytes) :
    finishSign p (sign sk msg ctx) = signWithContext p sk msg ctx := by
  rw [contract, signWithContext]
  split
  · unfold Backend.signBytes
    cases p.backend.sign sk (frame ctx msg) <;> rfl
  · rfl

theorem randomized_refines {R E : Type} (fill : R → Except E (Field 32)) (failed : p.Error)
    (sign : p.Secret → Bytes → Bytes → R → Except p.Error p.Signature)
    (contract : ∀ sk msg ctx rng, sign sk msg ctx rng =
      if ctx.length < 256 then
        match fill rng with
        | .error _ => .error failed
        | .ok rnd => p.randomized rnd sk (frame ctx msg)
      else .error p.badContext)
    (sk : p.Secret) (msg ctx : Bytes) (rng : R) :
    finishSign p (sign sk msg ctx rng) =
      signRandomized p sk msg ctx ((fill rng).mapError fun _ => failed) := by
  rw [contract, signRandomized.eq_def]
  split
  · cases fill rng with
    | error => rfl
    | ok rnd =>
      simp only [Except.mapError, Backend.signBytes, hedged]
      cases p.randomized rnd sk (frame ctx msg) <;> rfl
  · rfl

theorem verify_refines {E : Type} (array : Bytes → Except E (Field sig))
    (size : ∀ xs, (array xs).toOption = parse sig xs)
    (verify : p.Key → Bytes → Bytes → p.Signature → Bool)
    (contract : ∀ k msg ctx s, verify k msg ctx s =
      (ctx.length < 256 && p.backend.verify k (frame ctx msg) s))
    (vk : VerifyingKey p) (msg ctx raw : Bytes) :
    (match array raw with
     | .error _ => false
     | .ok v => (p.sigs.decode v).any (verify vk.key msg ctx)) =
      verifyWithContext p vk msg ctx raw := by
  rw [verifyWithContext, Codec.read, ← size raw]
  cases array raw with
  | error => rfl
  | ok v =>
    simp only [Except.toOption, Option.bind_some]
    cases p.sigs.decode v with
    | none => rfl
    | some s => exact contract vk.key msg ctx s

/-- For every input seed the exported key can be read back, preserving
the wire encoding and checking both successful signing paths. -/
def ExportRoundtrip : Prop :=
  ∀ (seed : Field 32) (msg ctx : Bytes),
    let sk := fromSeed p seed
    let bytes := (asRef p (verifyingKey p sk)).toList
    ∃ vk, tryFrom p bytes = .ok vk ∧ (asRef p vk).toList = bytes ∧
      ∀ raw : Field sig, signWithContext p sk msg ctx = .ok raw ∨
        (∃ rng, signRandomized p sk msg ctx rng = .ok raw) →
          verifyWithContext p vk msg ctx raw.toList = true

theorem export_roundtrip (det : p.backend.Correct) (rnd : ∀ r, (hedged p r).Correct) :
    ExportRoundtrip p := by
  intro seed msg ctx
  refine ⟨verifyingKey p (fromSeed p seed), prepared_import p seed, rfl, ?_⟩
  rintro raw (ok | ⟨rng, ok⟩)
  · exact signed_verifies p det ok
  · exact randomized_verifies p rnd ok

end Dsa.Ml

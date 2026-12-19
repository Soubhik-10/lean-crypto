module

public import LeanCrypto.Signature

@[expose] public section
namespace Dsa.Slh
open LeanCrypto

abbrev Secret (n : Nat) := Field (4 * n)
abbrev Public (n : Nat) := Field (2 * n)

/-- Backend operations below the pure-mode framing and wire codecs. -/
structure Engine (n w : Nat) (Sig Error : Type) where
  root : Field n → Field n → Field n
  sign : Secret n → Bytes → Field n → Except Error Sig
  verify : Public n → Bytes → Sig → Bool
  sigs : Codec Sig w
  error : Error

variable {n w : Nat} {Sig Error : Type} (b : Engine n w Sig Error)

/-- Three draws from the caller's RNG. Entropy and independence are outside this model. -/
def new (seed prf pkSeed : Field n) : Secret n :=
  ⟨(seed.toList ++ prf.toList ++ pkSeed.toList ++ (b.root seed pkSeed).toList).toArray,
    by simp; omega⟩

def verifyingKey (sk : Secret n) : Public n :=
  ⟨(sk.toList.drop (2 * n)).toArray, by simp; omega⟩

def pkSeed (sk : Secret n) : Field n :=
  ⟨((verifyingKey sk).toList.take n).toArray, by simp; omega⟩

theorem generated_key (seed prf p : Field n) :
    (verifyingKey (new b seed prf p)).toList = p.toList ++ (b.root seed p).toList ∧
    (pkSeed (new b seed prf p)).toList = p.toList := by
  have len : (seed.toList ++ prf.toList).length = 2 * n := by simp; omega
  have key : (verifyingKey (new b seed prf p)).toList =
      p.toList ++ (b.root seed p).toList := by
    simp only [verifyingKey, new, Vector.toList_mk]
    rw [List.append_assoc (seed.toList ++ prf.toList), ← len, List.drop_left]
  refine ⟨key, ?_⟩
  simp only [pkSeed, Vector.toList_mk, key]
  exact List.take_left' (by simp)

def debug (_ : Secret n) : String := "SigningKey { .. }"

/-- Formatting is independent of all four encoded fields. -/
theorem debug_redacted (sk other : Secret n) :
    debug sk = debug other ∧ debug sk = "SigningKey { .. }" := by simp [debug]

/-- Exact-length raw imports retain the embedded root without recomputing it. -/
theorem imported_secret {xs : Bytes} {sk : Secret n} (ok : parse (4 * n) xs = some sk) :
    sk.toList = xs ∧ (verifyingKey sk).toList = xs.drop (2 * n) := by
  rw [parse_iff.mp ok]
  simp [verifyingKey]

theorem imported_public {xs : Bytes} {pk : Public n} (ok : parse (2 * n) xs = some pk) :
    pk.toList = xs := (parse_iff.mp ok).symm

theorem imports (sk : Secret n) (pk : Public n) :
    parse (4 * n) sk.toList = some sk ∧ parse (2 * n) pk.toList = some pk :=
  ⟨parse_exact _, parse_exact _⟩

theorem import_widths (xs : Bytes) :
    (xs.length ≠ 4 * n → parse (4 * n) xs = none) ∧
    (xs.length ≠ 2 * n → parse (2 * n) xs = none) :=
  ⟨parse_wrong_length, parse_wrong_length⟩

/-- The caller supplies the RustCrypto error for a secret key, or Error::new()
for the public array conversion. The successful value stores the same bytes. -/
def tryFrom (size : Nat) (failure : Error) (xs : Bytes) : Except Error (Field size) :=
  match parse size xs with
  | some v => .ok v
  | none => .error failure

theorem try_from_bytes (failure : Error) (xs : Bytes) (v : Field n) :
    tryFrom n failure xs = .ok v ↔ xs = v.toList := by
  rw [← parse_iff]
  cases h : parse n xs <;> simp [tryFrom, h]

theorem try_from_error (size : Nat) (failure : Error) (xs : Bytes) :
    tryFrom size failure xs = .error failure ↔ xs.length ≠ size := by
  by_cases h : xs.length = size <;> simp [tryFrom, parse, h]

/-- Only secrets consistent with key generation are covered by correctness. -/
def Valid (sk : Secret n) : Prop := ∃ seed prf p, sk = new b seed prf p

theorem generated_valid (seed prf p : Field n) : Valid b (new b seed prf p) :=
  ⟨seed, prf, p, rfl⟩

/-- Assumption on success of the raw algorithm, before framing, encoding or parsing. -/
def Correct : Prop :=
  ∀ seed prf p m r s, b.sign (new b seed prf p) m r = .ok s →
    ∀ pk : Public n, pk.toList = p.toList ++ (b.root seed p).toList → b.verify pk m s = true

def signWithContext (sk : Secret n) (msg ctx : Bytes) : Except Error (Field w) :=
  if ctx.length < 256 then (b.sign sk (frame ctx msg) (pkSeed sk)).map b.sigs.encode
  else .error b.error

def verifyWithContext (pk : Public n) (msg ctx raw : Bytes) : Bool :=
  ctx.length < 256 && (b.sigs.read raw).any (b.verify pk (frame ctx msg))

/-- Record the requested byte count separately from success or failure. -/
def signRandomized {E : Type} (sk : Secret n) (msg ctx : Bytes)
    (rng : (size : Nat) → Except E (Field size)) : Option Nat × Except Error (Field w) :=
  if ctx.length < 256 then
    (some n, match rng n with
      | .error _ => .error b.error
      | .ok r => (b.sign sk (frame ctx msg) r).map b.sigs.encode)
  else (none, .error b.error)

variable {E : Type} (rng : (size : Nat) → Except E (Field size))

/-- RustCrypto's pure-mode call with separate arguments. The outer none denotes
a failed fixed-array conversion of opt_rand, distinct from a signing error. -/
def signCall (sk : Secret n) (msg ctx : Bytes) (optRand : Option Bytes) :
    Option (Except Error (Field w)) :=
  if 255 < ctx.length then some (.error b.error)
  else (parse n (optRand.getD (pkSeed sk).toList)).map fun r =>
    (b.sign sk (frame ctx msg) r).map b.sigs.encode

theorem deterministic_call (sk : Secret n) (msg ctx : Bytes) :
    signCall b sk msg ctx none = some (signWithContext b sk msg ctx) := by
  by_cases h : ctx.length < 256
  · simp [signCall, signWithContext, h, show ¬ 255 < ctx.length by omega, parse_exact]
  · simp [signCall, signWithContext, h, show 255 < ctx.length by omega]

/-- Model a successful fill as overwriting the prefix with the RNG output.
This holds even for an arbitrary initial buffer of the public key width. -/
theorem random_slice (buffer : Public n) (r : Field n) :
    let xs := buffer.toList
    let k := xs.length / 2
    let filled := r.toList ++ xs.drop k
    k ≤ xs.length ∧ k = n ∧ filled.take k = r.toList ∧ filled.drop k = xs.drop k := by
  dsimp only
  have len : buffer.toList.length / 2 = n := by simp
  refine ⟨Nat.div_le_self _ _, len, ?_, ?_⟩
  · exact List.take_left' (by simp)
  · exact List.drop_left' (by simp)

/-- Outer none covers an invalid slice or failed randomizer conversion. -/
def randomizedCall (sk : Secret n) (msg ctx : Bytes) (buffer : Public n) :
    Option (Option Nat × Except Error (Field w)) :=
  if 255 < ctx.length then some (none, .error b.error)
  else
    let xs := buffer.toList
    let k := xs.length / 2
    if k > xs.length then none
    else match rng k with
      | .error _ => some (some k, .error b.error)
      | .ok r =>
        let filled := r.toList ++ xs.drop k
        (signCall b sk msg ctx (some (filled.take k))).map fun result => (some k, result)

theorem randomized_call (sk : Secret n) (msg ctx : Bytes) (buffer : Public n) :
    randomizedCall b rng sk msg ctx buffer = some (signRandomized b sk msg ctx rng) := by
  by_cases h : ctx.length < 256
  · have short : ¬ 255 < ctx.length := by omega
    have len : buffer.toList.length / 2 = n := by simp
    have bound : ¬ n > buffer.toList.length := by simp; omega
    rw [randomizedCall, ite_eq_right short, signRandomized, ite_eq_left h]
    dsimp only
    rw [len, ite_eq_right bound]
    cases hr : rng n with
    | error e => rfl
    | ok r =>
      have filled : (r.toList ++ buffer.toList.drop n).take n = r.toList := by
        simpa only [len] using (random_slice buffer r).2.2.1
      simp [filled, signCall, short, parse_exact]
  · simp [randomizedCall, signRandomized, h, show 255 < ctx.length by omega]

theorem context_limit (sk : Secret n) (pk : Public n) (msg ctx raw : Bytes)
    (h : 256 ≤ ctx.length) :
    signWithContext b sk msg ctx = .error b.error ∧
    signRandomized b sk msg ctx rng = (none, .error b.error) ∧
    verifyWithContext b pk msg ctx raw = false := by
  simp [signWithContext, signRandomized, verifyWithContext, Nat.not_lt.mpr h]

theorem rng_length (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256) :
    (signRandomized b sk msg ctx rng).1 = some ((verifyingKey sk).toList.length / 2) := by
  simp [signRandomized, h]

theorem rng_failure (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256)
    {e : E} (err : rng n = .error e) :
    signRandomized b sk msg ctx rng = (some n, .error b.error) := by
  simp [signRandomized, h, err]

theorem deterministic_input (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256) :
    signWithContext b sk msg ctx =
      (b.sign sk (0 :: ctx.length.toUInt8 :: (ctx ++ msg)) (pkSeed sk)).map b.sigs.encode := by
  simp [signWithContext, h, frame]

theorem sign_failure (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256)
    {e : Error} (err : b.sign sk (frame ctx msg) (pkSeed sk) = .error e) :
    signWithContext b sk msg ctx = .error e := by
  simp [signWithContext, h, err, Except.map]

theorem randomized_input (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256)
    {r : Field n} (ok : rng n = .ok r) :
    signRandomized b sk msg ctx rng =
      (some n, (b.sign sk (frame ctx msg) r).map b.sigs.encode) := by
  simp [signRandomized, h, ok]

theorem randomized_failure (sk : Secret n) (msg ctx : Bytes) (h : ctx.length < 256)
    {r : Field n} (draw : rng n = .ok r) {e : Error} (err : b.sign sk (frame ctx msg) r = .error e) :
    signRandomized b sk msg ctx rng = (some n, .error e) := by
  rw [randomized_input b rng sk msg ctx h draw, err]
  rfl

theorem malformed (pk : Public n) (msg ctx raw : Bytes) (bad : b.sigs.read raw = none) :
    verifyWithContext b pk msg ctx raw = false := by
  simp [verifyWithContext, bad]

theorem wrong_length (pk : Public n) (msg ctx raw : Bytes) (bad : raw.length ≠ w) :
    verifyWithContext b pk msg ctx raw = false :=
  malformed b pk msg ctx raw (b.sigs.wrong_length bad)

/-- The wrapper handles a parser error and reduces the backend Result to a Bool.
Cloning the fixed-width public key preserves its bytes. -/
theorem verify_refines (parseSig : Bytes → Except Error Sig)
    (decoder : ∀ xs, (parseSig xs).toOption = b.sigs.read xs)
    (verify : Public n → Bytes → Bytes → Sig → Except Error Unit)
    (contract : ∀ pk msg ctx s, ctx.length < 256 →
      (verify pk msg ctx s).toOption.isSome = b.verify pk (frame ctx msg) s)
    (pk : Public n) (msg ctx raw : Bytes) :
    (if 255 < ctx.length then false else
      match parseSig raw with
      | .error _ => false
      | .ok s => (verify pk msg ctx s).toOption.isSome) =
        verifyWithContext b pk msg ctx raw := by
  rw [verifyWithContext, ← decoder raw]
  by_cases h : ctx.length < 256
  · rw [ite_eq_right (by omega), decide_eq_true h, Bool.true_and]
    cases parseSig raw with
    | error => rfl
    | ok s => exact contract pk msg ctx s h
  · simp [h, show 255 < ctx.length by omega]

theorem verify_encoded (pk : Public n) (msg ctx : Bytes) (h : ctx.length < 256) (s : Sig) :
    verifyWithContext b pk msg ctx (b.sigs.encode s).toList =
      b.verify pk (0 :: ctx.length.toUInt8 :: (ctx ++ msg)) s := by
  rw [verifyWithContext, b.sigs.read_iff.mpr rfl]
  simp [h, frame]

theorem encoded_verifies (correct : Correct b) {sk : Secret n} (valid : Valid b sk)
    {msg ctx : Bytes} (h : ctx.length < 256) {r : Field n} {raw : Field w}
    (ok : (b.sign sk (frame ctx msg) r).map b.sigs.encode = .ok raw) :
    verifyWithContext b (verifyingKey sk) msg ctx raw.toList = true := by
  obtain ⟨seed, prf, p, rfl⟩ := valid
  cases hs : b.sign (new b seed prf p) (frame ctx msg) r with
  | error e => simp [hs, Except.map] at ok
  | ok s =>
    rw [hs] at ok
    cases ok
    rw [verify_encoded b _ _ _ h]
    exact correct _ _ _ _ _ _ hs _ (generated_key b seed prf p).1

theorem signed_verifies (correct : Correct b) {sk : Secret n} (valid : Valid b sk)
    {msg ctx : Bytes} {raw : Field w} (ok : signWithContext b sk msg ctx = .ok raw) :
    verifyWithContext b (verifyingKey sk) msg ctx raw.toList = true := by
  unfold signWithContext at ok
  split at ok
  · next h => exact encoded_verifies b correct valid h ok
  · contradiction

theorem randomized_verifies (correct : Correct b) {sk : Secret n} (valid : Valid b sk)
    {msg ctx : Bytes} {raw : Field w} (ok : (signRandomized b sk msg ctx rng).2 = .ok raw) :
    verifyWithContext b (verifyingKey sk) msg ctx raw.toList = true := by
  by_cases h : ctx.length < 256
  · cases hr : rng n with
    | error e => simp [signRandomized, h, hr] at ok
    | ok r =>
      rw [randomized_input b rng _ _ _ h hr] at ok
      exact encoded_verifies b correct valid h ok
  · simp [signRandomized, h] at ok

/-- Generate and export a key pair, then use the reimported keys for both signing modes. -/
def Roundtrip : Prop :=
  ∀ seed prf p : Field n,
    let key := new b seed prf p
    ∃ (sk : Secret n) (pk : Public n),
      tryFrom (4 * n) b.error key.toList = .ok sk ∧
      tryFrom (2 * n) b.error (verifyingKey key).toList = .ok pk ∧
      ∀ (msg ctx : Bytes) (raw : Field w),
        let verifies := verifyWithContext b pk msg ctx raw.toList = true
        (signWithContext b sk msg ctx = .ok raw → verifies) ∧
        ∀ {E : Type} (draw : (size : Nat) → Except E (Field size)),
          (signRandomized b sk msg ctx draw).2 = .ok raw → verifies

theorem generated_roundtrip (correct : Correct b) : Roundtrip b := by
  intro seed prf p
  have valid := generated_valid b seed prf p
  refine ⟨new b seed prf p, verifyingKey (new b seed prf p),
    (try_from_bytes _ _ _).mpr rfl, (try_from_bytes _ _ _).mpr rfl, ?_⟩
  intro msg ctx raw
  exact ⟨fun ok => signed_verifies b correct valid ok,
    fun {_} draw ok => randomized_verifies b draw correct valid ok⟩

end Dsa.Slh

import Ecdsa.Prehash

namespace Ecdsa.Nonce
open LeanCrypto Adapters.Sha2

def streamHash (v : Variant) (parts : List Bytes) :=
  Adapters.Sha2.finish compressBlock v (parts.foldl (update compressBlock) (start v))

def pad (key : Bytes) := key ++ List.replicate (128 - key.length) (0 : UInt8)

def mask (key : Bytes) (b : UInt8) := key.map (· ^^^ b)

/-- SimpleHmac reuses its inner key buffer to construct the outer pad. -/
def simple (v : Variant) (key : Bytes) (parts : List Bytes) :=
  let k := if 128 < key.length then streamHash v [key] else key
  let inner := mask (pad k) 0x36
  let outer := mask inner (0x5c ^^^ 0x36)
  streamHash v [outer, streamHash v (inner :: parts)]

def hmac (v : Variant) (key msg : Bytes) :=
  let k := pad (if 128 < key.length then hash v key else key)
  hash v (mask k 0x5c ++ hash v (mask k 0x36 ++ msg))

theorem hmac_eq (v : Variant) (key : Bytes) (parts : List Bytes) :
    simple v key parts = hmac v key parts.flatten := by
  have pads (x : UInt8) : x ^^^ 0x36 ^^^ (0x5c ^^^ 0x36) = x ^^^ 0x5c := by
    rw [UInt8.xor_assoc]
    rfl
  simp only [simple, streamHash, incremental, hmac, hash, mask, List.map_map, Function.comp_def, pads]
  simp

theorem key_width (v : Variant) (key : Bytes) :
    (pad (if 128 < key.length then hash v key else key)).length = 128 := by
  have bound : size v ≤ 128 := by cases v <;> decide
  unfold pad
  split <;> simp only [List.length_append, List.length_replicate, hash_size] <;> omega

structure Generator where
  k : Bytes
  v : Bytes

def change (v : Variant) (g : Generator) (tag : UInt8) (parts : List Bytes) :=
  let k := simple v g.k (g.v :: [tag] :: parts)
  Generator.mk k (simple v k [g.v])

def refresh (v : Variant) (g : Generator) (parts : List Bytes) :=
  let g := change v g 0 parts
  if parts.isEmpty then g else change v g 1 parts

def round (v : Variant) (g : Generator) (tag : UInt8) (material : Bytes) :=
  let k := hmac v g.k (g.v ++ [tag] ++ material)
  Generator.mk k (hmac v k g.v)

theorem change_eq (v : Variant) (g : Generator) (tag : UInt8) (parts : List Bytes) :
    change v g tag parts = round v g tag parts.flatten := by
  simp [change, round, hmac_eq]

def initialKV (v : Variant) : Generator :=
  ⟨List.replicate (size v) 0, List.replicate (size v) 1⟩

def seed (v : Variant) (material : Bytes) :=
  round v (round v (initialKV v) 0 material) 1 material

/-- One invocation of fill_bytes. At most two digest blocks are needed.
    The full last V is retained even when only two output bytes are used. -/
def fill (v : Variant) (g : Generator) : Bytes × Generator :=
  let a := simple v g.k [g.v]
  let (out, last) := if width v ≤ a.length then (a.take (width v), a) else
    let b := simple v g.k [a]
    (a ++ b.take (width v - a.length), b)
  (out, refresh v ⟨g.k, last⟩ [])

theorem fill_blocks (v : Variant) (g : Generator) :
    let a := hmac v g.k g.v
    let b := hmac v g.k a
    fill v g = (if width v = 48 then (a, round v ⟨g.k,a⟩ 0 [])
      else (a ++ b.take 2, round v ⟨g.k,b⟩ 0 [])) ∧
    (fill v g).1.length = width v ∧ (fill v g).2.k.length = size v ∧
    (fill v g).2.v.length = size v := by
  have len (k x : Bytes) : (hmac v k x).length = size v := hash_size _ _
  have refresh0 (s : Generator) : refresh v s [] = round v s 0 [] := by
    simp [refresh, change_eq]
  cases v <;> simp [fill, hmac_eq, len, refresh0, width, size, Rust.P384.SECRET_KEY_BYTES,
    Rust.P521.SECRET_KEY_BYTES, Rust.P384.DIGEST_BYTES, Rust.P521.DIGEST_BYTES, round]
  exact List.take_of_length_le (Nat.le_of_eq (len _ _))

def candidate (v : Variant) (g : Generator) := bits2int v (fill v g).1

/-- None means fill_next_k must try again with the *advanced* generator. -/
def draw (v : Variant) (g : Generator) : Option Nat × Generator :=
  let k := candidate v g
  (if k ≠ 0 ∧ k < order v then
    some (BigEndian.decode (BigEndian.encode (width v) k)) else none, (fill v g).2)

theorem fill_next_k (v : Variant) (g : Generator) :
    draw v g = (if candidate v g ≠ 0 ∧ candidate v g < order v then some (candidate v g)
      else none, (fill v g).2) := by
  have bound := (digest_scalar v (fill v g).1).2
  have fit : candidate v g < 256^width v := Nat.lt_of_lt_of_le bound (sizes v).2.2.1
  rw [draw, BigEndian.toNat_bigEndian _ _ fit]

/-- Arithmetic parameters supply the affine x coordinate (or failure) and
    inversion. Modular products are the decoded Montgomery operations. -/
def attempt (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d e k : Nat) :=
  (x k).map fun a =>
    let r := a % order v
    (r, inv k * (e + r*d) % order v)

abbrev Pair := Option (Nat × Nat)

/-- Observe a finite number of DRBG fills, including inner rejections.
    Only accepted scalars contribute to Common.attempts. -/
def trace (v : Variant) (op : Nat → Pair) (g : Generator) : Nat → List Pair
  | 0 => []
  | n+1 =>
    let (k, next) := draw v g
    match k with
    | none => trace v op next n
    | some a => op a :: trace v op next n

theorem reject_candidate (v : Variant) (op : Nat → Pair) (g : Generator) (n : Nat)
    (bad : candidate v g = 0 ∨ order v ≤ candidate v g) :
    trace v op g (n+1) = trace v op (fill v g).2 n := by
  rw [trace, fill_next_k, ite_eq_right (by omega)]

theorem sign_step (v : Variant) (op : Nat → Pair) (g : Generator) (n : Nat)
    (ok : valid (order v) (candidate v g)) :
    let result := attempts (trace v op g (n+1))
    (op (candidate v g) = none → result = .error) ∧
    ∀ r s, op (candidate v g) = some (r,s) →
      ((r = 0 ∨ s = 0) → result = attempts (trace v op (fill v g).2 n)) ∧
      (r ≠ 0 → s ≠ 0 → result = .signed r s) := by
  unfold valid at ok
  rw [trace, fill_next_k, ite_eq_left ok]
  dsimp only
  constructor
  · intro h
    rw [h, attempts]
  · intro r s h
    rw [h]
    exact ⟨fun bad => retry r s bad _, fun hr hs => accept r s hr hs _⟩

/-- Progress is separate. Once a finite prefix reaches a return, every
    longer prefix yields the same result, including affine failure. -/
theorem stable (v : Variant) (op : Nat → Pair) (g : Generator) (n more : Nat)
    (returned : attempts (trace v op g n) ≠ .waiting) :
    attempts (trace v op g (n + more)) = attempts (trace v op g n) := by
  induction n generalizing g with
  | zero => exact (returned rfl).elim
  | succ n ih =>
    rw [Nat.succ_add]
    simp only [trace] at returned ⊢
    cases hd : draw v g with
    | mk k next =>
      rw [hd] at returned
      cases k with
      | none => exact ih _ returned
      | some a =>
        dsimp only at returned ⊢
        cases ha : op a with
        | none => rfl
        | some rs =>
          rw [ha] at returned
          simp only [attempts] at returned ⊢
          split
          · rfl
          · next h => exact ih _ (by rwa [ite_eq_right h] at returned)

def makeGenerator (v : Variant) (secret input entropy modulus : Bytes) : Generator :=
  let (secret, input, entropy, modulus) := Rust.generatorArgs secret input entropy modulus
  let q := BigEndian.decode modulus
  let z := bits2int v input
  let reduced := if z < q then z else z - q
  refresh v (initialKV v) [secret, BigEndian.encode secret.length reduced, entropy]

theorem arguments (v : Variant) (d : Nat) (input entropy : Bytes) (hd : valid (order v) d) :
    let secret := BigEndian.encode (width v) d
    let modulus := BigEndian.encode (container v) (order v)
    BigEndian.decode secret = d ∧ BigEndian.decode modulus = order v ∧
    makeGenerator v secret input entropy modulus =
      seed v (secret ++ BigEndian.encode (width v) (digestScalar v input) ++ entropy) := by
  have bound := Nat.lt_of_lt_of_le (sizes v).2.1 (sizes v).2.2.1
  have fit := Nat.lt_trans hd.2 bound
  have padded := Nat.lt_of_lt_of_le bound
    (Nat.pow_le_pow_right (by decide) (sizes v).2.2.2.2.1)
  have len : (BigEndian.encode (width v) d).length = width v := by simp [BigEndian.encode]
  refine ⟨BigEndian.toNat_bigEndian _ _ fit, BigEndian.toNat_bigEndian _ _ padded, ?_⟩
  simp [makeGenerator, Rust.generatorArgs, BigEndian.toNat_bigEndian _ _ padded, len, refresh, change_eq, seed,
    once _ _ (Nat.lt_trans (digest_scalar v input).2 (order_bound v)), (digest_scalar v input).1]

/-- The first component counts calls to try_fill_bytes. The length guard
    precedes the draw. An absent entropy value models a failed draw. -/
def request (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (rng : Option (Vector UInt8 (width v))) (n : Nat) : Nat × Outcome :=
  sign input.length rng.isSome <| match rng with
  | none => []
  | some entropy =>
    let g := makeGenerator v (BigEndian.encode (width v) d) input entropy.toList
      (BigEndian.encode (container v) (order v))
    trace v (attempt v x inv d (digestScalar v input)) g n

theorem guards (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (rng : Option (Vector UInt8 (width v))) (n : Nat) :
    ((input.length = 0 ∨ 2^32 ≤ 8 * input.length) → request v x inv d input rng n = (0, .error)) ∧
    (0 < input.length ∧ input.length < 2^29 →
      (request v x inv d input rng n).1 = 1 ∧ request v x inv d input none n = (1, .error)) := by
  constructor
  · intro bad
    unfold request sign
    rw [ite_eq_left (show input.length = 0 ∨ 2^29 ≤ input.length by omega)]
  · intro good
    constructor
    · unfold request sign
      rw [ite_eq_right (show ¬ (input.length = 0 ∨ 2^29 ≤ input.length) by omega)]
    · exact (sign_errors input.length (Nat.ne_of_gt good.1) good.2 []).2.1

def expected (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d e : Nat)
    (entropy : Bytes) (n : Nat) :=
  let material := BigEndian.encode (width v) d ++ BigEndian.encode (width v) e ++ entropy
  (1, attempts (trace v (attempt v x inv d e) (seed v material) n))

theorem hedged (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (entropy : Vector UInt8 (width v)) (n : Nat)
    (hd : valid (order v) d) (h : input ≠ []) (fits : input.length < 2^29) :
    request v x inv d input (some entropy) n =
      expected v x inv d (bits2int v input % order v) entropy.toList n := by
  simp [request, sign, h, Nat.not_le.mpr fits, (arguments v d input entropy.toList hd).2.2,
    (digest_scalar v input).1, expected]

theorem fixed_sign (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (entropy : Vector UInt8 (width v)) (n : Nat)
    (hd : valid (order v) d) (len : input.length = size v) :
    request v x inv d input (some entropy) n =
      expected v x inv d (BigEndian.decode input % order v) entropy.toList n := by
  have bound : 0 < size v ∧ size v < 2^29 := by cases v <;> decide
  have nonempty : input ≠ [] := by intro h; simp [h] at len; omega
  rw [hedged _ _ _ _ _ _ _ hd nonempty (by omega), ← (digest_scalar v input).1,
    (fixed v input len).1]

theorem message_sign (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (message : Bytes) (entropy : Vector UInt8 (width v)) (n : Nat) (hd : valid (order v) d) :
    request v x inv d (hash v message) (some entropy) n =
      expected v x inv d (BigEndian.decode (hash v message) % order v) entropy.toList n :=
  fixed_sign v x inv d _ entropy n hd (hash_size v message)

theorem p384 (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (entropy : Vector UInt8 48) (n : Nat)
    (hd : valid Rust.P384.SCALAR_ORDER d) (h : input ≠ []) (fits : input.length < 2^29) :
    request .sha384 x inv d input (some entropy) n =
      expected .sha384 x inv d (BigEndian.decode (input.take 48) % Rust.P384.SCALAR_ORDER)
        entropy.toList n := by
  refine Eq.trans (hedged .sha384 x inv d input entropy n hd h fits) ?_
  rw [(truncation _ _).1, (truncation _ _).2]
  rw [ite_eq_right (by simp [bits, Rust.P384.bits]), Nat.pow_zero, Nat.div_one]
  rfl

theorem p521 (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (entropy : Vector UInt8 66) (n : Nat)
    (hd : valid Rust.P521.SCALAR_ORDER d) (h : input ≠ []) (fits : input.length < 2^29) :
    request .sha512 x inv d input (some entropy) n =
      expected .sha512 x inv d (BigEndian.decode (input.take 66) /
        (if 66 ≤ input.length then 128 else 1) % Rust.P521.SCALAR_ORDER) entropy.toList n := by
  refine Eq.trans (hedged .sha512 x inv d input entropy n hd h fits) ?_
  rw [(truncation _ _).1, (truncation _ _).2]
  simp only [bits, Rust.P521.bits, true_and]
  split <;> rfl

end Ecdsa.Nonce

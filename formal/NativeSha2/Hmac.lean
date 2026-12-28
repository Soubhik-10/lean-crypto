import NativeSha2.Streaming
import Ecdsa.Nonce

namespace NativeSha2.Hmac
open LeanCrypto Adapters.Sha2 Ecdsa Ecdsa.Nonce

/-- Both cfg branches select the same hash. The digest and DRBG sizes agree. -/
theorem associations :
    Rust.P384.hashes = [384, 384] ∧ Rust.P521.hashes = [512, 512] ∧
    Source.blockBytes = 128 ∧ Source.p384Out = 48 ∧ Source.p521Out = 64 ∧
    Source.p384Out = size .sha384 ∧ Source.p521Out = size .sha512 := by decide

private theorem size_le (v : Variant) : size v ≤ 64 := by cases v <;> decide

/-- Only digest-sized keys reach SimpleHmac in this generator. -/
def mac (v : Variant) (key : Bytes) (parts : List Bytes) :=
  let inner := mask (key ++ List.replicate (Source.blockBytes - key.length) 0) 0x36
  let outer := mask inner (0x5c ^^^ 0x36)
  NativeSha2.hash v [outer, NativeSha2.hash v (inner :: parts)]

private theorem stream_eq (v : Variant) (parts : List Bytes)
    (h : parts.flatten.length ≤ 512) :
    NativeSha2.hash v parts = streamHash v parts := by
  rw [NativeSha2.hash_eq _ _ (by omega), streamHash, Adapters.Sha2.incremental]

/-- The largest update material is V, one tag and three scalar-width fields.
    The second pass consumes a single pad block and the complete first digest. -/
theorem mac_eq (v : Variant) (key : Bytes) (parts : List Bytes)
    (hk : key.length = size v) (hp : parts.flatten.length ≤ 263) :
    mac v key parts = simple v key parts := by
  have bound := size_le v
  have short : ¬ 128 < key.length := by omega
  let inner := mask (pad key) 0x36
  let outer := mask inner (0x5c ^^^ 0x36)
  have hi : inner.length = 128 := by
    simp only [inner, mask, List.length_map, pad, List.length_append, List.length_replicate]
    omega
  have ho : outer.length = 128 := by simp [outer, mask, hi]
  have len : (streamHash v (inner :: parts)).length = size v := by
    rw [streamHash, Adapters.Sha2.incremental]
    exact hash_size v _
  rw [mac, block_size, simple, ite_eq_right short]
  change NativeSha2.hash v [outer, NativeSha2.hash v (inner :: parts)] = _
  rw [stream_eq v (inner :: parts) (by rw [List.flatten_cons, List.length_append, hi]; omega),
      stream_eq v [outer, streamHash v (inner :: parts)] (by simp [ho, len]; omega)]

def Valid (v : Variant) (g : Generator) := g.k.length = size v ∧ g.v.length = size v

def change (v : Variant) (g : Generator) (tag : UInt8) (parts : List Bytes) :=
  let k := mac v g.k (g.v :: [tag] :: parts)
  Generator.mk k (mac v k [g.v])

private theorem simple_size (v : Variant) (key : Bytes) (parts : List Bytes) :
    (simple v key parts).length = size v := by
  rw [hmac_eq]
  exact hash_size _ _

theorem change_eq (v : Variant) (g : Generator) (tag : UInt8) (parts : List Bytes)
    (hg : Valid v g) (hp : parts.flatten.length ≤ 198) :
    change v g tag parts = Nonce.change v g tag parts ∧ Valid v (Nonce.change v g tag parts) := by
  have bound := size_le v
  rw [change, Nonce.change, mac_eq v g.k _ hg.1 (by
    simp only [List.flatten_cons, List.length_append, hg.2, List.length_cons, List.length_nil]; omega)]
  rw [mac_eq v _ _ (simple_size _ _ _) (by simp [hg.2]; omega)]
  exact ⟨rfl, simple_size _ _ _, simple_size _ _ _⟩

def refresh (v : Variant) (g : Generator) (parts : List Bytes) :=
  let g := change v g 0 parts
  if parts.isEmpty then g else change v g 1 parts

theorem refresh_eq (v : Variant) (g : Generator) (parts : List Bytes)
    (hg : Valid v g) (hp : parts.flatten.length ≤ 198) :
    refresh v g parts = Nonce.refresh v g parts ∧ Valid v (Nonce.refresh v g parts) := by
  obtain ⟨eq, ok⟩ := change_eq v g 0 parts hg hp
  simp only [refresh, Nonce.refresh, eq]
  split
  · exact ⟨rfl, ok⟩
  · exact change_eq v _ _ _ ok hp

def fill (v : Variant) (g : Generator) : Bytes × Generator :=
  let a := mac v g.k [g.v]
  let (out, last) := if width v ≤ a.length then (a.take (width v), a) else
    let b := mac v g.k [a]
    (a ++ b.take (width v - a.length), b)
  (out, refresh v ⟨g.k, last⟩ [])

/-- Equality includes the complete last V passed into the post-fill refresh,
    even when P-521 uses only two bytes of that block in its candidate. -/
theorem fill_eq (v : Variant) (g : Generator) (hg : Valid v g) :
    fill v g = Nonce.fill v g := by
  have bound := size_le v
  simp only [fill, Nonce.fill, mac_eq v g.k [g.v] hg.1 (by simp [hg.2]; omega)]
  have last (parts : List Bytes) :
      refresh v ⟨g.k, simple v g.k parts⟩ [] = Nonce.refresh v ⟨g.k, simple v g.k parts⟩ [] :=
    (refresh_eq v ⟨g.k, simple v g.k parts⟩ [] ⟨hg.1, simple_size _ _ _⟩ (by decide)).1
  split
  · rw [last]
  · rw [mac_eq v g.k _ hg.1 (by simp [simple_size]; omega)]
    rw [last]

def draw (v : Variant) (g : Generator) : Option Nat × Generator :=
  let (raw, next) := fill v g
  let k := bits2int v raw
  (if k ≠ 0 ∧ k < order v then some k else none, next)

theorem draw_eq (v : Variant) (g : Generator) (hg : Valid v g) :
    draw v g = Nonce.draw v g ∧ Valid v (Nonce.draw v g).2 := by
  rw [draw, fill_eq v g hg, fill_next_k]
  exact ⟨rfl, (fill_blocks v g).2.2⟩

def trace (v : Variant) (op : Nat → Pair) (g : Generator) : Nat → List Pair
  | 0 => []
  | n+1 =>
    let (k, next) := draw v g
    match k with
    | none => trace v op next n
    | some a => op a :: trace v op next n

/-- Include rejected draws as well as attempts that retry or return. -/
theorem trace_eq (v : Variant) (op : Nat → Pair) (g : Generator) (hg : Valid v g) (n : Nat) :
    trace v op g n = Nonce.trace v op g n := by
  induction n generalizing g with
  | zero => rfl
  | succ n ih =>
    obtain ⟨eq, ok⟩ := draw_eq v g hg
    simp only [trace, Nonce.trace, eq, ih _ ok]
    cases (Nonce.draw v g).1 <;> rfl

def initial (v : Variant) (d : Nat) (input : Bytes) (entropy : Vector UInt8 (width v)) :=
  refresh v (initialKV v) [BigEndian.encode (width v) d,
    BigEndian.encode (width v) (digestScalar v input), entropy.toList]

theorem initial_eq (v : Variant) (d : Nat) (input : Bytes) (entropy : Vector UInt8 (width v))
    (hd : valid (order v) d) :
    initial v d input entropy = makeGenerator v (BigEndian.encode (width v) d) input
      entropy.toList (BigEndian.encode (container v) (order v)) ∧
    Valid v (initial v d input entropy) := by
  let parts := [BigEndian.encode (width v) d,
    BigEndian.encode (width v) (digestScalar v input), entropy.toList]
  have limit : width v ≤ 66 := by cases v <;> decide
  have h : parts.flatten.length ≤ 198 := by simp [parts, BigEndian.encode]; omega
  obtain ⟨eq, ok⟩ := refresh_eq v (initialKV v) parts (by simp [Valid, initialKV]) h
  refine ⟨?_, by change Valid v (refresh v (initialKV v) parts); rwa [eq]⟩
  rw [(arguments v d input entropy.toList hd).2.2]
  exact eq.trans (by simp [Nonce.refresh, parts, Nonce.change_eq, seed])

/-- Prehash slices are passed directly to scalar conversion. RNG failure
    and invalid lengths are observable together with the entropy call count. -/
def request (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (rng : Option (Vector UInt8 (width v))) (n : Nat) : Nat × Outcome :=
  sign input.length rng.isSome <| match rng with
  | none => []
  | some entropy =>
    trace v (attempt v x inv d (digestScalar v input)) (initial v d input entropy) n

theorem request_eq (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (rng : Option (Vector UInt8 (width v))) (n : Nat) (hd : valid (order v) d) :
    request v x inv d input rng n = Nonce.request v x inv d input rng n := by
  cases rng with
  | none => rfl
  | some entropy =>
    obtain ⟨eq, ok⟩ := initial_eq v d input entropy hd
    simp only [request, Nonce.request]
    rw [trace_eq v _ _ ok, eq]

theorem failure (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (input : Bytes) (n : Nat) :
    request v x inv d input none n =
      (if input.length = 0 ∨ 2^29 ≤ input.length then 0 else 1, .error) := by
  unfold request sign
  split <;> rfl

/-- A Rust slice on targets with at most 64-bit usize is short enough.
    The output is a valid signing prehash on either curve. -/
theorem message_eq (v : Variant) (x : Nat → Option Nat) (inv : Nat → Nat) (d : Nat)
    (msg : Bytes) (rng : Option (Vector UInt8 (width v))) (n : Nat)
    (hd : valid (order v) d) (fits : msg.length < 2^64) :
    let input := NativeSha2.hash v [msg]
    0 < input.length ∧ input.length < 2^29 ∧
    request v x inv d input rng n = Nonce.request v x inv d (Nonce.hash v msg) rng n := by
  have len : 0 < size v ∧ size v < 2^29 := by cases v <;> decide
  have eq : NativeSha2.hash v [msg] = Nonce.hash v msg := by
    rw [NativeSha2.hash_eq _ _ (by simp; omega), List.flatten_cons, List.flatten_nil, List.append_nil]
    rfl
  simp only [eq, hash_size, request_eq _ _ _ _ _ _ _ hd, len.1, len.2, and_self]

end NativeSha2.Hmac

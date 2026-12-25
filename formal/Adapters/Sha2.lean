module

public import LeanCrypto.BigEndian

/-! Byte-aligned SHA-384 and SHA-512 framing (FIPS 180-4, §§5–6).
The compression function is a parameter. This is a model, independent of Rust. -/
@[expose] public section
namespace Adapters.Sha2
open LeanCrypto

inductive Variant where
  | sha384 | sha512

abbrev State := Vector UInt64 8

def initial : Variant → State
  | .sha384 => #v[0xcbbb9d5dc1059ed8, 0x629a292a367cd507, 0x9159015a3070dd17, 0x152fecd8f70e5939,
                  0x67332667ffc00b31, 0x8eb44a8768581511, 0xdb0c2e0d64f98fa7, 0x47b5481dbefa4fa4]
  | .sha512 => #v[0x6a09e667f3bcc908, 0xbb67ae8584caa73b, 0x3c6ef372fe94f82b, 0xa54ff53a5f1d36f1,
                  0x510e527fade682d1, 0x9b05688c2b3e6c1f, 0x1f83d9abfb41bd6b, 0x5be0cd19137e2179]

/-- Check each IV word against the fractional part of the specified square root.
The pair supplies the prime and the integer part of its square root. -/
def checkRoot (word : UInt64) (p : Nat × Nat) : Bool :=
  let x := p.2 * 2^64 + word.toNat
  decide (x^2 ≤ p.1 * 2^128 ∧ p.1 * 2^128 < (x + 1)^2)

theorem initial_words (v : Variant) :
    List.zipWith checkRoot (initial v).toList (match v with
      | .sha384 => [(23,4),(29,5),(31,5),(37,6),(41,6),(43,6),(47,6),(53,7)]
      | .sha512 => [(2,1),(3,1),(5,2),(7,2),(11,3),(13,3),(17,4),(19,4)]) =
      List.replicate 8 true := by
  cases v <;> simp [initial, checkRoot, List.zipWith]

def zeros (n : Nat) : Nat :=
  if n % 128 < 112 then 111 - n % 128 else 239 - n % 128

def padding (n : Nat) : Bytes :=
  0x80 :: List.replicate (zeros n) 0 ++ BigEndian.encode 16 (8 * n)

/-- Including the seven low bits of the marker, the zero count is the least
nonnegative solution to the FIPS 180-4 §5.1.2 bit-length congruence. -/
theorem minimal_zeros (n : Nat) :
    (8 * n + 1 + (7 + 8 * zeros n)) % 1024 = 896 ∧
    ∀ k, (8 * n + 1 + k) % 1024 = 896 → 7 + 8 * zeros n ≤ k := by
  unfold zeros
  split <;> constructor <;> intros <;> omega

theorem padding_layout (n : Nat) (h : 8 * n < 2^128) :
    (padding n).take (zeros n + 1) = 0x80 :: List.replicate (zeros n) 0 ∧
    ((padding n).drop (zeros n + 1)).length = 16 ∧
    BigEndian.decode ((padding n).drop (zeros n + 1)) = 8 * n := by
  have he := BigEndian.toNat_bigEndian 16 (8 * n) h
  have width : (BigEndian.encode 16 (8 * n)).length = 16 := by simp [BigEndian.encode]
  simp [padding, he, width]

theorem final_blocks (n : Nat) :
    n % 128 + (padding n).length = if n % 128 < 112 then 128 else 256 := by
  simp only [padding, List.length_append, List.length_cons, List.length_replicate,
    BigEndian.encode, List.length_map, List.length_reverse, List.length_range, zeros]
  split <;> omega

def load (xs : Bytes) : UInt64 := (BigEndian.decode xs).toUInt64
def store (x : UInt64) : Bytes := BigEndian.encode 8 x.toNat
def words (xs : Bytes) : List UInt64 := (chunks xs 8).map load

theorem load_word (xs : Bytes) (h : xs.length = 8) :
    (load xs).toNat = BigEndian.decode xs ∧ store (load xs) = xs := by
  have hb := BigEndian.toNat_lt xs
  rw [h] at hb
  have he : (load xs).toNat = BigEndian.decode xs := by
    simp [load, Nat.mod_eq_of_lt (show BigEndian.decode xs < 2^64 from hb)]
  exact ⟨he, by rw [store, he, ← h, BigEndian.bigEndian_toNat]⟩

private theorem full_chunks (xs : Bytes) (size n : Nat) (hs : 0 < size)
    (h : xs.length = size * n) :
    (chunks xs size).flatten = xs ∧ ∀ b ∈ chunks xs size, b.length = size := by
  suffices ∃ bs : List Bytes, bs.flatten = xs ∧ ∀ b ∈ bs, b.length = size by
    obtain ⟨bs, rfl, hw⟩ := this
    rw [chunks_flatten bs size hs hw]
    exact ⟨rfl, hw⟩
  induction n generalizing xs with
  | zero =>
    simp at h
    exact ⟨[], by simp [h]⟩
  | succ n ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨bs, hbs, hw⟩ := ih (xs.drop size) (by simp [h])
    refine ⟨xs.take size :: bs, by simp [hbs], ?_⟩
    simpa [List.length_take_of_le (show size ≤ xs.length by omega)] using hw

theorem load_block (block : Bytes) (h : block.length = 128) :
    (words block).length = 16 ∧ ((words block).map store).flatten = block := by
  obtain ⟨hf, hw⟩ := full_chunks block 8 16 (by decide) h
  have len := fields_length _ _ hw
  rw [hf, h] at len
  constructor
  · rw [words, List.length_map]
    omega
  · rw [words, List.map_map]
    have he : (chunks block 8).map (store ∘ load) = chunks block 8 := by
      calc
        _ = (chunks block 8).map id := List.map_congr_left fun b hb => (load_word b (hw b hb)).2
        _ = _ := List.map_id _
    rw [he, hf]

def output (v : Variant) (s : State) : Bytes :=
  ((s.toList.take (match v with | .sha384 => 6 | .sha512 => 8)).map store).flatten

theorem output_order (v : Variant) (s : State) :
    (output v s).length = (match v with | .sha384 => 48 | .sha512 => 64) ∧
    words (output v s) = (match v with | .sha384 => s.toList.take 6 | .sha512 => s.toList) := by
  have hw : ∀ xs : List UInt64, ∀ b ∈ xs.map store, b.length = 8 := by
    intro xs b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp hb
    simp [store, BigEndian.encode]
  have inv : load ∘ store = id := by
    funext x
    change (BigEndian.decode (BigEndian.encode 8 x.toNat)).toUInt64 = x
    rw [BigEndian.toNat_bigEndian 8 _ x.toNat_lt]
    exact UInt64.ofNat_toNat
  unfold output words
  rw [fields_length _ 8 (hw _), chunks_flatten _ 8 (by decide) (hw _), List.map_map, inv]
  cases v <;> simp [List.take_of_length_le (show s.toList.length ≤ 8 by simp)]

/-- The streaming model keeps just a chaining state, a partial block and the
total byte count. A compression step receives sixteen big-endian words. -/
structure Stream where
  state : State
  tail : Bytes
  count : Nat

abbrev Compress := State → List UInt64 → State

variable (compress : Compress) (v : Variant)

def process (s : State) (blocks : List Bytes) : State :=
  blocks.foldl (fun h b => compress h (words b)) s

def update (s : Stream) (input : Bytes) : Stream :=
  let bytes := s.tail ++ input
  let n := 128 * (bytes.length / 128)
  ⟨process compress s.state (chunks (bytes.take n) 128), bytes.drop n, s.count + input.length⟩

def start : Stream := ⟨initial v, [], 0⟩

def finish (s : Stream) : Bytes :=
  output v (update compress s (padding s.count)).state

def digest (msg : Bytes) : Bytes :=
  output v (process compress (initial v) (chunks (msg ++ padding msg.length) 128))

/-- Every invocation in the one-shot fold has sixteen input words. -/
theorem padded_blocks (msg : Bytes) :
    let padded := msg ++ padding msg.length
    (chunks padded 128).flatten = padded ∧
    ∀ block ∈ chunks padded 128, (words block).length = 16 := by
  let padded := msg ++ padding msg.length
  have h : padded.length = 128 * (padded.length / 128) := by
    have hb := final_blocks msg.length
    unfold padded
    rw [List.length_append]
    split at hb <;> omega
  obtain ⟨hf, hw⟩ := full_chunks padded 128 _ (by decide) h
  exact ⟨hf, fun b hb => (load_block b (hw b hb)).1⟩

/-- The processed prefix consists solely of complete blocks in input order. -/
def Valid (s : Stream) (msg : Bytes) : Prop :=
  s.count = msg.length ∧ s.tail.length < 128 ∧
  ∃ blocks : List Bytes, msg = blocks.flatten ++ s.tail ∧
    (∀ b ∈ blocks, b.length = 128) ∧ s.state = process compress (initial v) blocks

theorem update_valid {s : Stream} {msg : Bytes} (h : Valid compress v s msg) (input : Bytes) :
    Valid compress v (update compress s input) (msg ++ input) := by
  obtain ⟨hlen, _, blocks, hmsg, hw, hstate⟩ := h
  let bytes := s.tail ++ input
  let n := 128 * (bytes.length / 128)
  obtain ⟨hf, hb⟩ := full_chunks (bytes.take n) 128 (bytes.length / 128) (by decide)
    (List.length_take_of_le (Nat.mul_div_le _ _))
  refine ⟨by simp [update, hlen], ?_, blocks ++ chunks (bytes.take n) 128,
    ?_, List.forall_mem_append.mpr ⟨hw, hb⟩, ?_⟩
  · change (bytes.drop n).length < 128
    rw [List.length_drop]
    unfold n
    omega
  · rw [hmsg, List.flatten_append, hf, List.append_assoc, List.append_assoc]
    exact congrArg (blocks.flatten ++ ·) (List.take_append_drop n bytes).symm
  · simp only [update, hstate, process, List.foldl_append]
    rfl

theorem updates_valid (parts : List Bytes) :
    Valid compress v (parts.foldl (update compress) (start v)) parts.flatten := by
  suffices ∀ s msg, Valid compress v s msg →
      Valid compress v (parts.foldl (update compress) s) (msg ++ parts.flatten) by
    simpa using this (start v) [] ⟨rfl, by simp [start], [], rfl, by simp, rfl⟩
  induction parts with
  | nil => simp
  | cons input parts ih =>
    intro s msg h
    simpa using ih (update compress s input) (msg ++ input) (update_valid compress v h input)

/-- Arbitrary update boundaries give the same state after padding as splitting
the complete padded message into 128-byte blocks in one pass. -/
theorem incremental (parts : List Bytes) :
    finish compress v (parts.foldl (update compress) (start v)) = digest compress v parts.flatten := by
  have valid := updates_valid compress v parts
  unfold finish digest
  rw [valid.1]
  obtain ⟨_, htail, blocks, hm, hw, hs⟩ :=
    update_valid compress v valid (padding parts.flatten.length)
  have empty : (update compress (parts.foldl (update compress) (start v))
      (padding parts.flatten.length)).tail = [] := by
    have hlen := congrArg List.length hm
    rw [List.length_append, List.length_append, fields_length _ _ hw] at hlen
    have hb := final_blocks parts.flatten.length
    apply List.length_eq_zero_iff.mp
    split at hb <;> omega
  rw [empty, List.append_nil] at hm
  rw [hm, chunks_flatten _ 128 (by decide) hw, hs]

/-- Before reduction by the curve order, an exact-width prehash and a digest
of a message both fit without truncating a byte or shifting away bits. -/
theorem ecdsa_input (d : Bytes) (h : d.length = (match v with | .sha384 => 48 | .sha512 => 64)) :
    let raw := d.take (match v with | .sha384 => 48 | .sha512 => 66)
    raw = d ∧ raw.length * 8 - (match v with | .sha384 => 384 | .sha512 => 521) = 0 := by
  cases v <;> simp_all [List.take_of_length_le]

theorem digest_width (msg : Bytes) :
    (digest compress v msg).length = (match v with | .sha384 => 48 | .sha512 => 64) :=
  (output_order v _).1

end Adapters.Sha2

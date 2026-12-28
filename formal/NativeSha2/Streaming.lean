module

public import NativeSha2.Compression

/-! Rust State stores only the live prefix of its buffer here. Its length is
`used`. The counter models wrapping u128 arithmetic, bounded in the contract. -/
@[expose] public section
namespace NativeSha2
open LeanCrypto Adapters.Sha2

theorem block_size : Source.blockBytes = 128 := by decide

def start (v : Variant) : Stream :=
  ⟨match v with | .sha384 => Source.p384IV | .sha512 => Source.p521IV, [], 0⟩

theorem start_eq (v : Variant) : start v = Adapters.Sha2.start v := by cases v <;> rfl

/-- Direct block loop and the trailing partial copy in State::update. -/
def direct (s : State) (input : Bytes) (count : Nat) : Stream :=
  if input.length ≥ 128 then
    direct (compress s (input.take 128)) (input.drop 128) count
  else ⟨s, input, count⟩
termination_by input.length
decreasing_by simp; omega

def update (s : Stream) (input : Bytes) : Stream :=
  let count := (s.count + input.length) % 2^128
  if s.tail.length ≠ 0 then
    let n := min input.length (128 - s.tail.length)
    let buffer := s.tail ++ input.take n
    if buffer.length < 128 then ⟨s.state, buffer, count⟩
    else direct (compress s.state buffer) (input.drop n) count
  else direct s.state input count

/-- Filling a partial buffer produces the same first block and remainder as
handling the pending bytes in one pass, including an early return. -/
theorem refill (s : Stream) (input : Bytes) (h : s.tail.length < 128) :
    update s input = direct s.state (s.tail ++ input) ((s.count + input.length) % 2^128) := by
  unfold update
  split
  · conv => rhs; rw [direct]
    simp only [List.length_append, List.length_take, List.take_append, List.drop_append,
      List.take_of_length_le (show s.tail.length ≤ 128 by omega),
      List.drop_eq_nil_iff.mpr (show s.tail.length ≤ 128 by omega), List.nil_append]
    split
    · rw [ite_eq_right (by omega), Nat.min_eq_left (by omega), List.take_of_length_le (by omega)]
    · rw [ite_eq_left (by omega), Nat.min_eq_right (by omega)]
  · rw [List.length_eq_zero_iff.mp (by omega : s.tail.length = 0), List.nil_append]

private theorem direct_blocks (s : State) (input : Bytes) (count : Nat) :
    let out := direct s input count
    out.count = count ∧ out.tail.length < 128 ∧
    ∃ blocks : List Bytes, input = blocks.flatten ++ out.tail ∧
      (∀ b ∈ blocks, b.length = 128) ∧ out.state = process compressBlock s blocks := by
  induction s, input using direct.induct with
  | case1 s input full ih =>
    rw [direct, ite_eq_left full]
    obtain ⟨hc, ht, blocks, split, hw, hs⟩ := ih
    have width : (input.take 128).length = 128 := List.length_take_of_le full
    refine ⟨hc, ht, input.take 128 :: blocks, ?_, ?_, ?_⟩
    · rw [List.flatten_cons, List.append_assoc, ← split, List.take_append_drop]
    · simpa only [List.forall_mem_cons] using And.intro width hw
    · rw [hs, compress_eq _ _ width]
      rfl
  | case2 s input short =>
    rw [direct, ite_eq_right short]
    exact ⟨rfl, Nat.lt_of_not_ge short, [], rfl, by simp, rfl⟩

theorem update_valid (v : Variant) {s : Stream} {msg : Bytes}
    (valid : Valid compressBlock v s msg) (input : Bytes)
    (bound : 8 * (msg ++ input).length < 2^128) :
    Valid compressBlock v (update s input) (msg ++ input) := by
  obtain ⟨hc, ht, prev, hm, hw, hs⟩ := valid
  rw [refill _ _ ht, hc, ← List.length_append, Nat.mod_eq_of_lt (by omega)]
  obtain ⟨count, tail, blocks, split, widths, state⟩ :=
    direct_blocks s.state (s.tail ++ input) (msg ++ input).length
  refine ⟨count, tail, prev ++ blocks, ?_, List.forall_mem_append.mpr ⟨hw, widths⟩, ?_⟩
  · rw [List.flatten_append, List.append_assoc, ← split, ← List.append_assoc, ← hm]
  · rw [state, hs]
    simp only [process, List.foldl_append]

theorem updates_valid (v : Variant) (parts : List Bytes) (bound : 8 * parts.flatten.length < 2^128) :
    Valid compressBlock v (parts.foldl update (start v)) parts.flatten := by
  suffices ∀ s msg, Valid compressBlock v s msg → 8 * (msg ++ parts.flatten).length < 2^128 →
      Valid compressBlock v (parts.foldl update s) (msg ++ parts.flatten) by
    rw [start_eq]
    exact this (Adapters.Sha2.start v) [] ⟨rfl, by simp [Adapters.Sha2.start], [], rfl, by simp, rfl⟩ bound
  clear bound
  induction parts with
  | nil =>
    intro s msg valid _
    simpa using valid
  | cons input parts ih =>
    intro s msg valid h
    rw [List.flatten_cons, ← List.append_assoc] at h
    have shorter : 8 * (msg ++ input).length < 2^128 := by
      rw [List.length_append] at h
      omega
    simpa using ih (update s input) (msg ++ input) (update_valid v valid input shorter) h

/-- State::finish writes the marker, clears the suffix and optionally flushes
the first block. The final 16 bytes hold the big-endian u128 bit count. -/
def lastBlocks (s : Stream) : List Bytes :=
  let length := BigEndian.encode 16 ((s.count * Source.factor) % 2^128)
  let head := s.tail ++ [Source.marker]
  if s.tail.length ≥ Source.cut then
    [head ++ List.replicate (128 - head.length) 0, List.replicate Source.offset 0 ++ length]
  else [head ++ List.replicate (Source.offset - head.length) 0 ++ length]

theorem last_blocks (s : Stream) (h : s.tail.length = s.count % 128)
    (bound : 8 * s.count < 2^128) :
    (lastBlocks s).flatten = s.tail ++ padding s.count ∧
    ∀ b ∈ lastBlocks s, b.length = 128 := by
  have len : (BigEndian.encode 16 (8 * s.count)).length = 16 := by simp [BigEndian.encode]
  simp only [lastBlocks, Source.factor, Source.cut, Source.offset, Source.marker,
    Nat.mul_comm s.count 8, Nat.mod_eq_of_lt bound, padding, zeros, List.length_append,
    List.length_singleton, h]
  split
  · rw [ite_eq_right (by omega : ¬ s.count % 128 < 112)]
    constructor
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        List.nil_append, List.cons_append]
      rw [← List.append_assoc (List.replicate _ _), List.replicate_append_replicate,
        show 128 - (s.count % 128 + 1) + 112 = 239 - s.count % 128 by omega]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        List.length_append, List.length_replicate, List.length_singleton, h, len]
      omega
  · rw [ite_eq_left (by omega : s.count % 128 < 112)]
    constructor
    · simp only [List.flatten_cons, List.flatten_nil, List.append_nil, List.append_assoc,
        List.nil_append, List.cons_append, show 112 - (s.count % 128 + 1) = 111 - s.count % 128 by omega]
    · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true, and_true,
        List.length_append, List.length_replicate, List.length_singleton, h, len]
      omega

def outBytes : Variant → Nat
  | .sha384 => Source.p384Out
  | .sha512 => Source.p521Out

def write (v : Variant) (s : State) : Bytes :=
  ((s.toList.take (outBytes v / Source.storeWidth)).map fun x =>
    BigEndian.encode Source.storeWidth x.toNat).flatten

theorem write_eq (v : Variant) (s : State) : write v s = output v s := by cases v <;> rfl

/-- as_chunks_mut consumes the entire output, including at the SHA-384 truncation. -/
theorem output_length (v : Variant) (s : State) : (write v s).length = outBytes v := by
  rw [write_eq, (output_order v s).1]
  cases v <;> rfl

def finish (v : Variant) (s : Stream) : Bytes :=
  write v ((lastBlocks s).foldl compress s.state)

private theorem fold_eq (blocks : List Bytes) (s : State)
    (width : ∀ b ∈ blocks, b.length = 128) :
    blocks.foldl compress s = process compressBlock s blocks := by
  induction blocks generalizing s with
  | nil => simp only [process, List.foldl_nil]
  | cons b rest ih =>
    rw [List.foldl_cons, compress_eq _ _ (width b (by simp)), ih _ (by
      intro x hx
      exact width x (List.mem_cons_of_mem _ hx))]
    simp only [process, List.foldl_cons]

theorem finish_eq (v : Variant) (s : Stream) (msg : Bytes)
    (valid : Valid compressBlock v s msg) (bound : 8 * msg.length < 2^128) :
    finish v s = digest compressBlock v msg := by
  obtain ⟨count, short, blocks, split, widths, state⟩ := valid
  have used : s.tail.length = s.count % 128 := by
    rw [count, split, List.length_append, fields_length _ _ widths]
    omega
  obtain ⟨flat, full⟩ := last_blocks s used (by omega)
  have padded : msg ++ padding msg.length = (blocks ++ lastBlocks s).flatten := by
    rw [List.flatten_append, flat, count, ← List.append_assoc, ← split]
  rw [finish, write_eq, fold_eq _ _ full, digest, padded,
    chunks_flatten _ 128 (by decide) (List.forall_mem_append.mpr ⟨widths, full⟩), state]
  simp only [process, List.foldl_append]

def hash (v : Variant) (parts : List Bytes) := finish v (parts.foldl update (start v))

/-- Both variants, for every list of updates with a representable bit length. -/
theorem hash_eq (v : Variant) (parts : List Bytes) (bound : 8 * parts.flatten.length < 2^128) :
    hash v parts = digest compressBlock v parts.flatten :=
  finish_eq v _ _ (updates_valid v parts bound) bound

theorem incremental (v : Variant) (parts : List Bytes) (bound : 8 * parts.flatten.length < 2^128) :
    hash v parts = hash v [parts.flatten] := by
  rw [hash_eq _ _ bound, hash_eq _ _ (by simpa using bound)]
  simp

/-- The byte slice and right shift at the start of digest_scalar, before
integer decoding and modular reduction. Both sign and verify use this path. -/
def scalarInput (v : Variant) (d : Bytes) : Bytes × Nat :=
  let bytes := match v with | .sha384 => Source.p384Bytes | .sha512 => Source.p521Bytes
  let bits := match v with | .sha384 => Source.p384Bits | .sha512 => Source.p521Bits
  let raw := d.take (min d.length bytes)
  (raw, raw.length * 8 - bits)

def digestBytes : Variant → Nat
  | .sha384 => Source.p384Digest
  | .sha512 => Source.p521Digest

/-- sign_prehash and verify_prehash pass the exact-width digest unchanged. -/
theorem prehash (v : Variant) (d : Bytes) (h : d.length = digestBytes v) :
    scalarInput v d = (d, 0) := by
  cases v <;> simp [scalarInput, digestBytes, Source.p384Bytes, Source.p521Bytes,
    Source.p384Bits, Source.p521Bits, Source.p384Digest, Source.p521Digest] at h ⊢ <;>
    simp [h, List.take_of_length_le]

/-- For the P-384/SHA-384 and P-521/SHA-512 message wrappers, hashing once
gives exactly the same bytes and shift as supplying the reference digest. -/
theorem message (v : Variant) (msg : Bytes) (bound : 8 * msg.length < 2^128) :
    (hash v [msg]).length = digestBytes v ∧
    scalarInput v (hash v [msg]) = (digest compressBlock v msg, 0) := by
  rw [hash_eq _ _ (by simpa using bound), List.flatten_cons, List.flatten_nil, List.append_nil]
  have width : (digest compressBlock v msg).length = digestBytes v := by
    rw [digest_width]
    cases v <;> rfl
  exact ⟨width, prehash v _ width⟩

end NativeSha2

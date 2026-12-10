module

public import Statement.LeanSphincs

@[expose] public section

/-! Functional model of the RustCrypto SHAKE256 update/finalize/read interface.
The cursor counts bytes returned since finalization. The model may recompute a prefix
when reading. Only the bytes and cursor are observable at this library boundary. -/

namespace Implementation.Shake256

open HashSig.OverPermutation (shake256 squeezeWith rateBytes)
open LeanVM.Semantics (KeccakState)
open LeanVM.Protocol.KeccakHash (rate wordBytes)
open Sphincs Sphincs.KeyGenerationAndSigning

variable (π : KeccakState → Id KeccakState)

private theorem rate_length (s : KeccakState) : (rateBytes s).length = 136 := by
  simp [rateBytes, List.length_flatMap, wordBytes]
  <;> decide

private theorem squeeze_length (n : Nat) (s : KeccakState) :
    (squeezeWith π n s).run.length = 136 * (n + 1) := by
  induction n generalizing s with
  | zero => exact rate_length s
  | succ n ih =>
    change (rateBytes s ++ (squeezeWith π n (π s)).run).length = _
    rw [List.length_append, rate_length, ih]
    omega

private theorem squeeze_prefix {m n : Nat} (h : m ≤ n) (s : KeccakState) :
    (squeezeWith π m s).run <+: (squeezeWith π n s).run := by
  induction m generalizing n s with
  | zero =>
    cases n with
    | zero => exact ⟨[], List.append_nil _⟩
    | succ n => exact ⟨_, rfl⟩
  | succ m ih =>
    cases n with
    | zero => omega
    | succ n =>
      obtain ⟨tail, ht⟩ := ih (Nat.le_of_succ_le_succ h) (π s)
      refine ⟨tail, ?_⟩
      change (rateBytes s ++ (squeezeWith π m (π s)).run) ++ tail =
        rateBytes s ++ (squeezeWith π n (π s)).run
      rw [List.append_assoc, ht]

theorem take_shake256 {m n : Nat} (h : m ≤ n) (input : List UInt8) :
    (shake256 π input n).take m = shake256 π input m := by
  unfold shake256
  dsimp only [Bind.bind, Pure.pure, Id.run]
  rw [List.take_take, Nat.min_eq_left h]
  let state := HashSig.OverPermutation.shakeAbsorbWith π (input.length / rate)
    (Vector.replicate 25 0) input
  obtain ⟨tail, ht⟩ := squeeze_prefix π
    (m := (m - 1) / rate) (n := (n - 1) / rate) (by unfold rate; omega)
    state
  change (squeezeWith π ((n - 1) / rate) state).run.take m =
    (squeezeWith π ((m - 1) / rate) state).run.take m
  rw [← ht, List.take_append_of_le_length]
  rw [squeeze_length]
  unfold rate
  omega

/-- Finalizing after updates retains their concatenated input and starts at offset zero. -/
structure Reader where
  input : List UInt8
  offset : Nat := 0

def update (input chunk : List UInt8) : List UInt8 := input ++ chunk

def finalize (input : List UInt8) : Reader := ⟨input, 0⟩

def read (r : Reader) (n : Nat) : List UInt8 × Reader :=
  ((shake256 π r.input (r.offset + n)).drop r.offset, {r with offset := r.offset + n})

/-- Every read fills the whole Rust output slice, even when it spans rate blocks. -/
theorem read_length (r : Reader) (n : Nat) : (read π r n).1.length = n := by
  unfold read shake256
  dsimp only [Bind.bind, Pure.pure]
  rw [List.length_drop, List.length_take]
  have h := squeeze_length π ((r.offset + n - 1) / rate)
    (HashSig.OverPermutation.shakeAbsorbWith π (r.input.length / rate) (Vector.replicate 25 0) r.input)
  dsimp only [Id.run] at h
  unfold rate at *
  omega

theorem read_eq_slice (r : Reader) (n total : Nat) (h : r.offset + n ≤ total) :
    (read π r n).1 = ((shake256 π r.input total).drop r.offset).take n := by
  rw [List.take_drop, take_shake256 π h]
  rfl

/-- The two successive reads in expand_key select exactly the statement's two fields. -/
theorem read_expandKey (seed : SecretKey) :
    let r : Reader := finalize (update (update [] (keyDerivationPrefix ++ keysAddress.toBytes)) seed.bytes.toList)
    let (pk, next) := read π r 18
    let (prf, _) := read π next 32
    (HashSig.ofLittleEndianBytes 18 pk, HashSig.ofLittleEndianBytes 32 prf) =
      ((expandKey π seed).publicSeed, (expandKey π seed).secretPrfKey) := by
  let r : Reader := finalize (update (update [] (keyDerivationPrefix ++ keysAddress.toBytes)) seed.bytes.toList)
  change (HashSig.ofLittleEndianBytes 18 (read π r 18).1,
      HashSig.ofLittleEndianBytes 32 (read π (read π r 18).2 32).1) = _
  rw [read_eq_slice π r 18 50 (by change 18 ≤ 50; decide),
    read_eq_slice π (read π r 18).2 32 50 (by change 50 ≤ 50; decide)]
  rfl

/-- At the cursor after i 18-byte reads, the next read is secret i in the statement.
This applies to every FORS tree and WOTS key, including reads crossing rate blocks. -/
theorem read_secret (key : ExpandedKey) (domain : KeygenDomain) (count : Nat) (i : Fin count) :
    let addressBytes := HashSig.littleEndianBytes 18 key.publicSeed ++ (keygenDomainFields domain).toBytes
    let r := finalize (update (update [] addressBytes) key.secretSeed.bytes.toList)
    HashSig.ofLittleEndianBytes 18 (read π { r with offset := 18 * i.val } 18).1 =
      (secrets π key domain count) i := by
  dsimp only
  rw [read_eq_slice π _ 18 (18 * count) (by dsimp; omega)]
  rfl

end Implementation.Shake256

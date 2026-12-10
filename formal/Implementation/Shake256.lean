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
open Sphincs

variable (π : KeccakState → Id KeccakState)

private theorem rate_length (s : KeccakState) : (rateBytes s).length = 136 := by
  simp [rateBytes, List.length_flatMap, wordBytes]
  decide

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

private theorem shake_length (input : Bytes) (n : Nat) : (shake256 π input n).length = n := by
  simpa only [read, finalize,Nat.zero_add,List.drop_zero] using read_length π (finalize input) n

/-- The two successive reads of the keys-domain stream give the public seed and PRF key. -/
theorem read_expandKey (seed : SecretKey) (b : Nat) :
    let input := schemeTag ++ List.replicate 6 0 ++ bigEndian 1 b ++ address 0 0 AddressType.keys ++ seed.bytes.toList
    let r := finalize input
    let o := shake (m := Id) π input 50
    ((read π r 18).1, (read π (read π r 18).2 32).1) = (o.take 18, o.drop 18) := by
  dsimp only
  generalize (schemeTag ++ _ ++ _ ++ _ ++ seed.bytes.toList) = input
  rw [read_eq_slice π (finalize input) 18 50 (by change 18 ≤ 50; decide),read_eq_slice π _ 32 50 (by change 50 ≤ 50; decide)]
  change ((shake256 π input 50).take 18, ((shake256 π input 50).drop 18).take 32) = _
  have h : ((shake256 π input 50).drop 18).length ≤ 32 := by rw [List.length_drop,shake_length]; decide
  rw [List.take_of_length_le h]
  rfl

/-- Reading the next node from a FORS, WOTS or surrogate stream gives its indexed release secret. -/
theorem read_secret (P S addr : Bytes) (count : Nat) (i : Fin count) :
    (read π ⟨P ++ addr ++ S, 18*i.val⟩ 18).1 = (secrets (m := Id) π P S count addr).getD i.val [] := by
  rw [read_eq_slice π _ 18 (count * 18) (by dsimp; omega)]
  change _ = ((List.range (((shake256 π (P ++ addr ++ S) (count*18)).length + 18 - 1) / 18)).map
    (fun j => ((shake256 π (P ++ addr ++ S) (count*18)).drop (18*j)).take 18)).getD i.val []
  rw [shake_length]
  have h : (count * 18 + 18 - 1) / 18 = count := by omega
  rw [h]
  simp only [List.getD_eq_getElem?_getD,List.getElem?_map,List.getElem?_range i.isLt,Option.map_some,Option.getD_some]

end Implementation.Shake256

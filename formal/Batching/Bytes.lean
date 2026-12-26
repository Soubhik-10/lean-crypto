module
public import Batching.Keccak

@[expose] public section
namespace Batching.Bytes
open EthLib.Base EthLib.Cryptography.Hash.Keccak

/-- Eight consecutive bytes, in the order of u64::from_le_bytes. -/
def word (b : Nat → UInt8) (p : Nat) : UInt64 :=
  (b p).toUInt64 ||| (b (p+1)).toUInt64 <<< 8 ||| (b (p+2)).toUInt64 <<< 16 |||
  (b (p+3)).toUInt64 <<< 24 ||| (b (p+4)).toUInt64 <<< 32 |||
  (b (p+5)).toUInt64 <<< 40 ||| (b (p+6)).toUInt64 <<< 48 ||| (b (p+7)).toUInt64 <<< 56

theorem word_at (msg : ByteArray) (base p : Nat) :
    word (fun i => byteAtOrZero msg (base + i)) p = Internal.laneAt msg (base + p) := by
  simp only [word, Internal.laneAt, Nat.add_assoc]

theorem word_bit (a : Nat → UInt8) (p i : Nat) (hi : i < 64) :
    (word a p).toBitVec.getLsbD i =
      (a (p + i / 8)).toBitVec.getLsbD (i % 8) := by
  have h : i / 8 = 0 ∨ i / 8 = 1 ∨ i / 8 = 2 ∨ i / 8 = 3 ∨
      i / 8 = 4 ∨ i / 8 = 5 ∨ i / 8 = 6 ∨ i / 8 = 7 := by omega
  rcases h with h | h | h | h | h | h | h | h <;>
    simp (disch := omega) [word, h, Nat.mod_eq_sub_mul_div, BitVec.getLsbD_of_ge] <;> grind

theorem word_xor (a b : Nat → UInt8) (p : Nat) :
    word (fun i => a i ^^^ b i) p = word a p ^^^ word b p := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  rw [word_bit _ _ _ hi, UInt64.toBitVec_xor, BitVec.getLsbD_xor, word_bit _ _ _ hi, word_bit _ _ _ hi]
  simp

def marker (n : Nat) (v : UInt8) (i : Nat) : UInt8 := if i = n then v else 0

theorem word_marker (n i : Nat) (v : UInt8) :
    word (marker n v) (8*i) =
      if i = n / 8 then v.toUInt64 <<< (8 * (n % 8)).toUInt64 else 0 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  rw [word_bit _ _ _ hk]
  by_cases eq : 8*i + k/8 = n
  · have hi : i = n / 8 := by omega
    have hn : 8 * (n % 8) % 64 = 8 * (n % 8) := Nat.mod_eq_of_lt (by omega)
    simp [marker, eq, ite_eq_left hi, hk, hn, show ¬k < 8*(n%8) by omega,
      show k - 8*(n%8) = k%8 by omega]
  · by_cases same : i = n / 8
    · have hn : 8 * (n % 8) % 64 = 8 * (n % 8) := Nat.mod_eq_of_lt (by omega)
      by_cases lt : k < 8 * (n % 8)
      · simp [marker, eq, ite_eq_left same, hn, lt]
      · simp [marker, eq, ite_eq_left same, hn, BitVec.getLsbD_of_ge v.toBitVec _ (show 8 ≤ k - 8*(n%8) by omega)]
    · simp [marker, eq, same]

/-- The zip in the Rust block loop ends at lane 16. -/
def mix (s : State) (w : Nat → UInt64) : State :=
  ⟨s.a0 ^^^ w 0, s.a1 ^^^ w 1, s.a2 ^^^ w 2, s.a3 ^^^ w 3, s.a4 ^^^ w 4,
   s.a5 ^^^ w 5, s.a6 ^^^ w 6, s.a7 ^^^ w 7, s.a8 ^^^ w 8, s.a9 ^^^ w 9,
   s.a10 ^^^ w 10, s.a11 ^^^ w 11, s.a12 ^^^ w 12, s.a13 ^^^ w 13, s.a14 ^^^ w 14,
   s.a15 ^^^ w 15, s.a16 ^^^ w 16, s.a17, s.a18, s.a19, s.a20, s.a21, s.a22, s.a23, s.a24⟩

def block (s : State) (bytes : Nat → UInt8) := mix s fun i => word bytes (8*i)

theorem block_eq (s : State) (msg : ByteArray) (base : Nat) :
    block s (fun i => byteAtOrZero msg (base + i)) =
      Internal.absorbBlock 136 s (Internal.laneAt msg) base := by
  simp only [block, mix, word_at, Internal.absorbBlock, Internal.blockLane,
    show ∀ i : Nat, 8*i+8 ≤ 136 ↔ i < 17 by intro i; omega]
  simp

set_option maxHeartbeats 3000000 in
private theorem mix_one (s : State) (a : Nat → UInt64) (v : UInt64) (j : Nat) (h : j < 17) :
    mix s (fun i => a i ^^^ if i = j then v else 0) = (mix s a).xorLane j v := by
  match j with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 =>
    simp [mix, State.xorLane, UInt64.xor_assoc]
  | _ + 17 => omega

theorem block_marker (s : State) (a : Nat → UInt8) (n : Nat) (v : UInt8) (h : n < 136) :
    block s (fun i => a i ^^^ marker n v i) =
      Internal.xorBlockByte 136 (block s a) n v := by
  unfold Internal.xorBlockByte block
  rw [ite_eq_left (by omega)]
  simp only [word_xor, word_marker]
  exact mix_one _ _ _ _ (by omega)

/-- Complete words, then one zeroed 8-byte local holding the tail and
    delimiter. All higher words leave the sponge unchanged. -/
def staged (a : Nat → UInt8) (n : Nat) (suffix : UInt8) (i : Nat) : UInt8 :=
  if i / 8 < n / 8 then a i
  else if i / 8 = n / 8 then
    if i % 8 < n % 8 then a (n / 8 * 8 + i % 8)
    else if i % 8 = n % 8 then suffix else 0
  else 0

theorem staged_eq (a : Nat → UInt8) (n : Nat) (suffix : UInt8)
    (hz : ∀ i, n ≤ i → a i = 0) :
    staged a n suffix = fun i => a i ^^^ marker n suffix i := by
  funext i
  unfold staged marker
  by_cases lt : i < n
  · rw [ite_eq_right (by omega : i ≠ n), UInt8.xor_zero]
    split
    · rfl
    · rw [ite_eq_left (by omega : i/8 = n/8), ite_eq_left (by omega : i%8 < n%8)]
      congr 1
      omega
  · rw [hz i (by omega), UInt8.zero_xor]
    split <;> grind

def output (s : State) :=
  Internal.bytesOfLane s.a0 ++ Internal.bytesOfLane s.a1 ++
    Internal.bytesOfLane s.a2 ++ Internal.bytesOfLane s.a3

theorem output_eq (s : State) : output s = (Internal.squeeze256 s).toList := by rfl

end Batching.Bytes

module
public import Batching.Keccak
public import Statement.Fast.Keccak
import EthLib.Cryptography.Proofs.Hash.Keccak.Basic
@[expose] public section

namespace Batching.KeccakModel
open EthLib.Cryptography.Hash
open LeanVM.Semantics (KeccakState)

/-- Lane order is x + 5 * y in both implementations. -/
def toStatement (s : Keccak.State) : KeccakState :=
  #v[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9,
     s.a10, s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19,
     s.a20, s.a21, s.a22, s.a23, s.a24]

private theorem rotl_zero (x : UInt64) : Keccak.rotl x 0 = x := by
  apply UInt64.toBitVec_inj.1
  simp [Keccak.rotl, UInt64.toBitVec_or, UInt64.toBitVec_shiftRight]

theorem toStatement_round (i : Fin 24) (s : Keccak.State) :
    toStatement (Keccak.round i s) = LeanVM.Semantics.Keccak.round (toStatement s) Keccak.RC[i] := by
  rw [LeanVM.Fast.Keccak.round_eq_roundLanes]
  unfold Keccak.round Keccak.iota Keccak.chi Keccak.pi Keccak.rho Keccak.theta
  simp only [rotl_zero]
  rfl

private theorem toStatement_rounds (schedule : List (Fin 24)) (s : Keccak.State) :
    toStatement (schedule.foldl (fun a i => Keccak.round i a) s) =
      (schedule.map (fun i => Keccak.RC[i])).foldl LeanVM.Semantics.Keccak.round (toStatement s) := by
  rw [List.foldl_map]
  exact (List.foldl_hom toStatement (g₁ := fun a i => Keccak.round i a)
    (g₂ := fun a i => LeanVM.Semantics.Keccak.round a Keccak.RC[i]) (l := schedule) (init := s)
    (fun a i => (toStatement_round i a).symm)).symm

/-- All 24 EthLib rounds agree with the concrete permutation in the pinned leanVM statement. -/
theorem toStatement_permute (s : Keccak.State) :
    toStatement (Keccak.keccakF s) = LeanVM.Semantics.keccakF1600 (toStatement s) := by
  rw [← scalar_rounds, toStatement_rounds]
  rfl

open LeanVM.Protocol.KeccakHash

private theorem byte_at (data : List UInt8) (i : Nat) :
    EthLib.Base.byteAtOrZero ⟨data.toArray⟩ i = data.getD i 0 := by
  change (if h : i < data.toArray.size then data.toArray[i] else 0) = data.getD i 0
  by_cases h : i < data.length <;> simp [List.getD_eq_getElem?_getD, h]

theorem squeeze_bytes (s : Keccak.State) :
    (Keccak.Internal.squeeze256 s).toList = digestBytes #v[s.a0,s.a1,s.a2,s.a3] := by
  rfl

set_option maxHeartbeats 1500000 in
private theorem absorb_words (s : Keccak.State) (read : Nat → UInt64) (start : Nat) :
    toStatement (Keccak.Internal.absorbBlock 136 s read start) =
      Vector.ofFn (fun i : Fin 25 => if i.val < 17 then
        LeanVM.Semantics.Keccak.lane (toStatement s) i ^^^ read (start + 8 * i) else
        LeanVM.Semantics.Keccak.lane (toStatement s) i) := by
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  match i, hi with
  | n + 25, h => exact absurd h (by omega)
  | 0, _ | 1, _ | 2, _ | 3, _ | 4, _ | 5, _ | 6, _ | 7, _ | 8, _ | 9, _ | 10, _ | 11, _ | 12, _
  | 13, _ | 14, _ | 15, _ | 16, _ | 17, _ | 18, _ | 19, _ | 20, _ | 21, _ | 22, _ | 23, _ | 24, _ =>
    first | rfl | (change _ ^^^ (0 : UInt64) = _; apply UInt64.xor_zero)

private theorem read_lane_at (data : List UInt8) (start i : Nat) (hi : i < 17) :
    Keccak.Internal.laneAt ⟨data.toArray⟩ (start + 8 * i) =
      littleEndianLane ((data.drop start).take 136) i := by
  unfold Keccak.Internal.laneAt littleEndianLane
  rw [show List.range 8 = [0,1,2,3,4,5,6,7] by rfl]
  simp (disch := omega) [List.foldl_cons, byte_at, List.getD_eq_getElem?_getD,
    List.getElem?_take_of_lt, List.getElem?_drop, Nat.add_assoc]

theorem absorb_block_at (s : Keccak.State) (data : List UInt8) (start : Nat) :
    toStatement (Keccak.keccakF (Keccak.Internal.absorbBlock 136 s
      (Keccak.Internal.laneAt ⟨data.toArray⟩) start)) =
      (absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600 (toStatement s)
        ((data.drop start).take 136)).run := by
  simp only [toStatement_permute, absorb_words, absorbBlockWith, Id.run]
  apply congrArg LeanVM.Semantics.keccakF1600
  apply Vector.ext
  intro i hi
  simp only [Vector.getElem_ofFn]
  by_cases h : i < 17
  · simp [h, read_lane_at _ _ _ h]
  · simp [h]

/-- The offset-based EthLib reader and the statement's block recursion agree up to any
number of whole blocks, including their final state and the remaining message. -/
theorem absorb_blocks (n start : Nat) (s : Keccak.State) (data : List UInt8) :
    (absorbWith (m := Id) LeanVM.Semantics.keccakF1600 n (toStatement s) (data.drop start)).run =
    (absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600
      (toStatement (Keccak.Internal.absorbBlocks (m := Id) Keccak.keccakF 136
        (Keccak.Internal.laneAt ⟨data.toArray⟩) n start s))
      (padBlock (data.drop (start + n * 136)))).run := by
  induction n generalizing start s with
  | zero => rw [Nat.zero_mul, Nat.add_zero]; rfl
  | succ n ih =>
    let next := Keccak.keccakF (Keccak.Internal.absorbBlock 136 s
      (Keccak.Internal.laneAt ⟨data.toArray⟩) start)
    change (absorbWith (m := Id) LeanVM.Semantics.keccakF1600 n
      (absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600 (toStatement s)
        ((data.drop start).take 136)).run ((data.drop start).drop 136)).run =
      (absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600
        (toStatement (Keccak.Internal.absorbBlocks (m := Id) Keccak.keccakF 136
          (Keccak.Internal.laneAt ⟨data.toArray⟩) n (start + 136) next))
        (padBlock (data.drop (start + (n + 1) * 136)))).run
    rw [← absorb_block_at, List.drop_drop, show start + (n + 1) * 136 = (start + 136) + n * 136 by omega]
    exact ih (start + 136) next

private theorem pad_remainder (xs : List UInt8) (h : xs.length < 136) :
    padBlock xs = xs ++ (Keccak.padding 136 xs.length).data.toList := by
  apply List.ext_getElem
  · simp [padBlock, rate, Keccak.padding_data, Nat.mod_eq_of_lt h]
  · intro i hi _
    have hi' : i < 136 := by
      simp [padBlock, rate] at hi
      omega
    by_cases pre : i < xs.length
    · simp (disch := omega) [padBlock, rate, List.getElem_append_left]
    · have past : xs.length ≤ i := by omega
      have getPad (j : Nat) (hj : j < (Keccak.padding 136 xs.length).data.toList.length) :
          (Keccak.padding 136 xs.length).data.toList[j] = Keccak.paddingByte 136 xs.length j := by
        simp [Keccak.padding_data]
      by_cases first : i = xs.length <;> by_cases last : i = 135 <;>
        simp (disch := omega) [padBlock, rate, padFirst, padLast, List.getElem_modify,
          List.getElem_append_right past, getPad, Keccak.paddingByte, Nat.mod_eq_of_lt h,
          first, last] <;> (repeat' split) <;> first | rfl | omega

private theorem last_slice (data : List UInt8) :
    (((Keccak.pad 136 ⟨data.toArray⟩).data.toList).drop (136 * (data.length / 136))).take 136 =
      padBlock (data.drop (136 * (data.length / 136))) := by
  have h : (data.drop (136 * (data.length / 136))).length = data.length % 136 := by
    rw [List.length_drop]
    omega
  rw [pad_remainder _ (by omega), h, Keccak.padding_mod]
  have pos : 136 * (data.length / 136) ≤ data.length := by omega
  simp only [Keccak.pad, ByteArray.data_append, Array.toList_append,
    ByteArray.size, List.size_toArray, List.drop_append_of_le_length pos]
  apply List.take_of_length_le
  have plen : (Keccak.padding 136 data.length).data.size = 136 - data.length % 136 :=
    Keccak.size_padding _ _
  simpa only [List.length_append, h, Array.length_toList, plen] using (by omega : data.length % 136 + (136 - data.length % 136) ≤ 136)

private theorem sponge_state (data : List UInt8) :
    toStatement (Keccak.Internal.spongeAbsorb (m := Id) Keccak.keccakF 136 data.length
      (Keccak.Internal.laneAt ⟨data.toArray⟩)) =
      (absorbWith (m := Id) LeanVM.Semantics.keccakF1600 (data.length / 136)
        (Vector.replicate 25 0) data).run := by
  let msg : ByteArray := ⟨data.toArray⟩
  let n := data.length / 136
  have size : msg.size = data.length := List.size_toArray
  have hh := Keccak.stateBeforeLastPermutation_eq_pad (m := Id) Keccak.keccakF 136 msg
  simp only [Keccak.blockCount, Nat.add_sub_cancel, size] at hh
  rw [Keccak.absorbBlocks_pad _ _ _ _ _ _ (by rw [size]; omega)] at hh
  have full := absorb_blocks n 0 Keccak.State.zero data
  simp only [List.drop_zero, Nat.zero_add] at full
  change toStatement (Keccak.keccakF (Keccak.Internal.stateBeforeLastPermutation
    (m := Id) Keccak.keccakF 136 data.length (Keccak.Internal.laneAt msg))) = _
  rw [hh]
  let before := Keccak.Internal.absorbBlocks (m := Id) Keccak.keccakF 136
    (Keccak.Internal.laneAt msg) n 0 Keccak.State.zero
  let padded := (Keccak.pad 136 msg).data.toList
  have padded_bytes : (⟨padded.toArray⟩ : ByteArray) = Keccak.pad 136 msg := by
    simp [padded]
  have last := absorb_block_at before padded (136 * n)
  rw [padded_bytes] at last
  change toStatement (Keccak.keccakF (Keccak.Internal.absorbBlock 136 before
    (Keccak.Internal.laneAt (Keccak.pad 136 msg)) (136 * n))) = _
  rw [last]
  change (absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600 (toStatement before)
    ((((Keccak.pad 136 ⟨data.toArray⟩).data.toList).drop (136 * (data.length / 136))).take 136)).run = _
  rw [last_slice, Nat.mul_comm 136]
  exact full.symm

/-- The two concrete Keccak-256 hashes agree on all 32 digest bytes, for every message. -/
theorem keccak256_bytes (data : List UInt8) :
    (Keccak.keccak256 ⟨data.toArray⟩).toList = digestBytes (keccak256 data) := by
  unfold Keccak.keccak256
  rw [Keccak.keccak256With_eq_squeeze256]
  let s := Keccak.Internal.spongeAbsorb (m := Id) Keccak.keccakF 136 data.length
    (Keccak.Internal.laneAt ⟨data.toArray⟩)
  change (Keccak.Internal.squeeze256 s).toList = _
  rw [squeeze_bytes]
  let output (a : LeanVM.Semantics.KeccakState) : LeanVM.Protocol.Digest256 :=
    #v[LeanVM.Semantics.Keccak.lane a 0, LeanVM.Semantics.Keccak.lane a 1,
       LeanVM.Semantics.Keccak.lane a 2, LeanVM.Semantics.Keccak.lane a 3]
  change digestBytes (output (toStatement s)) = _
  rw [show toStatement s = _ from sponge_state data]
  rfl

end Batching.KeccakModel

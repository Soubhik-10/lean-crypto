module
public import RustCrypto.Hash.Keccak.Short.Load
public import RustCrypto.Hash.Keccak.Short.Tail
public import RustCrypto.Hash.Keccak.Loop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ShortHash
set_option maxHeartbeats 4000000
set_option maxRecDepth 16384
abbrev State := RustCrypto.Permutation.State

def highWord : U64 := ⟨1#64 <<< 63⟩

def padded (position : Usize) (last : Permutation.Word) (state : State) : State :=
  let first := state.set position last
  first.set 16#usize (fun lane => first[16]! lane ||| highWord)

@[simp] theorem word_or (a b : U64) : ByteBridge.word (a ||| b) = ByteBridge.word a ||| ByteBridge.word b := by rfl
@[simp] theorem toUInt_or (a b : U64) : Permutation.toUInt (a ||| b) = Permutation.toUInt a ||| Permutation.toUInt b := by rfl

/-- For the node preimage, the two unaligned bytes precede the suffix at bit 16. -/
theorem tail_node (input : Aeneas.Std.Array U8 58#usize) :
    ByteBridge.word (tailWord input) =
      EthLib.Cryptography.Hash.Keccak.Internal.laneAt (RustCrypto.bytes input.val) 56 ^^^ 65536 := by
  unfold tailWord
  rw [ByteBridge.decode_eight]
  have hl : input.val.length = 58 := input.property
  simp only [Aeneas.Std.Array.from_val]
  simp [EthLib.Cryptography.Hash.Keccak.Internal.laneAt, ByteBridge.byteAt_bytes, List.ofFn_succ,
    Aeneas.Std.Array.getElem!_Nat_eq]
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp
/-- For the parent preimage, the four unaligned bytes precede the suffix at bit 32. -/
theorem tail_parent (input : Aeneas.Std.Array U8 76#usize) :
    ByteBridge.word (tailWord input) =
      EthLib.Cryptography.Hash.Keccak.Internal.laneAt (RustCrypto.bytes input.val) 72 ^^^ 4294967296 := by
  unfold tailWord
  rw [ByteBridge.decode_eight]
  have hl : input.val.length = 76 := input.property
  simp only [Aeneas.Std.Array.from_val]
  simp [EthLib.Cryptography.Hash.Keccak.Internal.laneAt, ByteBridge.byteAt_bytes, List.ofFn_succ,
    Aeneas.Std.Array.getElem!_Nat_eq]
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  interval_cases i <;> simp


theorem padding_58 (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 58#usize) 2#usize)
    (state : State) (hstate : ∀ i < 25, ∀ lane : Fin 2,
      ByteBridge.word (state[i]! lane) = if i < 7 then
        EthLib.Cryptography.Hash.Keccak.Internal.laneAt
          (RustCrypto.bytes (inputs[lane.val]!).val) (8*i) else 0)
    (lane : Fin 2) :
    Batching.KeccakModel.project (Permutation.asModel (padded 7#usize (fun l => tailWord (inputs[l.val]!)) state)) lane =
      EthLib.Cryptography.Hash.Keccak.Internal.stateBeforeLastPermutation (m := Id)
        EthLib.Cryptography.Hash.Keccak.keccakF 136 58
        (EthLib.Cryptography.Hash.Keccak.Internal.laneAt (RustCrypto.bytes (inputs[lane.val]!).val)) := by
  have hinput : lane.val < inputs.val.length := by
    have hi := lane.isLt
    scalar_tac
  have hword (i : Nat) (hi : i < 25) :
      UInt64.ofBitVec ((state.val[i]'(by simpa using hi)) lane).bv =
        if i < 7 then EthLib.Cryptography.Hash.Keccak.Internal.laneAt
          (RustCrypto.bytes (inputs.val[lane.val]'hinput).val) (8*i) else 0 := by
    simpa only [ByteBridge.word, Aeneas.Std.Array.getElem!_Nat_eq,
      getElem!_pos state.val i (by simpa using hi),
      getElem!_pos inputs.val lane.val hinput] using hstate i hi lane
  have htail (i : Nat) (hi : 58 ≤ i) :
      EthLib.Cryptography.Hash.Keccak.Internal.laneAt
        (RustCrypto.bytes (inputs.val[lane.val]'hinput).val) i = 0 := by
    apply ByteBridge.laneAt_beyond
    have hlen := (inputs.val[lane.val]'hinput).property
    simpa using hi
  have hlast := tail_node (inputs.val[lane.val]'hinput)
  unfold ByteBridge.word at hlast
  simp (disch := scalar_tac) [padded, Permutation.asModel, Permutation.wordAt,
    Batching.KeccakModel.project, hword, htail, hlast,
    EthLib.Cryptography.Hash.Keccak.Internal.stateBeforeLastPermutation,
    EthLib.Cryptography.Hash.Keccak.Internal.absorbBlocks,
    EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock,
    EthLib.Cryptography.Hash.Keccak.Internal.blockLane,
    EthLib.Cryptography.Hash.Keccak.Internal.xorBlockByte,
    EthLib.Cryptography.Hash.Keccak.State.xorLane,
    EthLib.Cryptography.Hash.Keccak.State.zero, highWord, Permutation.toUInt]
  rfl

theorem padding_76 (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 76#usize) 2#usize)
    (state : State) (hstate : ∀ i < 25, ∀ lane : Fin 2,
      ByteBridge.word (state[i]! lane) = if i < 9 then
        EthLib.Cryptography.Hash.Keccak.Internal.laneAt
          (RustCrypto.bytes (inputs[lane.val]!).val) (8*i) else 0)
    (lane : Fin 2) :
    Batching.KeccakModel.project (Permutation.asModel (padded 9#usize (fun l => tailWord (inputs[l.val]!)) state)) lane =
      EthLib.Cryptography.Hash.Keccak.Internal.stateBeforeLastPermutation (m := Id)
        EthLib.Cryptography.Hash.Keccak.keccakF 136 76
        (EthLib.Cryptography.Hash.Keccak.Internal.laneAt (RustCrypto.bytes (inputs[lane.val]!).val)) := by
  have hinput : lane.val < inputs.val.length := by
    have hi := lane.isLt
    scalar_tac
  have hword (i : Nat) (hi : i < 25) :
      UInt64.ofBitVec ((state.val[i]'(by simpa using hi)) lane).bv =
        if i < 9 then EthLib.Cryptography.Hash.Keccak.Internal.laneAt
          (RustCrypto.bytes (inputs.val[lane.val]'hinput).val) (8*i) else 0 := by
    simpa only [ByteBridge.word, Aeneas.Std.Array.getElem!_Nat_eq,
      getElem!_pos state.val i (by simpa using hi),
      getElem!_pos inputs.val lane.val hinput] using hstate i hi lane
  have htail (i : Nat) (hi : 76 ≤ i) :
      EthLib.Cryptography.Hash.Keccak.Internal.laneAt
        (RustCrypto.bytes (inputs.val[lane.val]'hinput).val) i = 0 := by
    apply ByteBridge.laneAt_beyond
    have hlen := (inputs.val[lane.val]'hinput).property
    simpa using hi
  have hlast := tail_parent (inputs.val[lane.val]'hinput)
  unfold ByteBridge.word at hlast
  simp (disch := scalar_tac) [padded, Permutation.asModel, Permutation.wordAt,
    Batching.KeccakModel.project, hword, htail, hlast,
    EthLib.Cryptography.Hash.Keccak.Internal.stateBeforeLastPermutation,
    EthLib.Cryptography.Hash.Keccak.Internal.absorbBlocks,
    EthLib.Cryptography.Hash.Keccak.Internal.absorbBlock,
    EthLib.Cryptography.Hash.Keccak.Internal.blockLane,
    EthLib.Cryptography.Hash.Keccak.Internal.xorBlockByte,
    EthLib.Cryptography.Hash.Keccak.State.xorLane,
    EthLib.Cryptography.Hash.Keccak.State.zero, highWord, Permutation.toUInt]
  rfl

end RustCrypto.ShortHash

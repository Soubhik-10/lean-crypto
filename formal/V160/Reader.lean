module

public import SharedShake.Optimized
public import Implementation.Shake256
public import RustCrypto.Hash.Statement
public import LeanCrypto.BigEndian
import all SharedShake.Optimized

@[expose] public section
namespace V160.Production.Reader
open LeanCrypto LeanCrypto.Shake SharedShake SharedShake.Optimized
open Batching.KeccakModel (project toStatement toStatement_permute)
open LeanVM.Semantics (KeccakState keccakF1600)
open leanSphincs

set_option maxHeartbeats 1500000
set_option maxRecDepth 4096
attribute [local irreducible] keccak keccakF1600

private def encode (s : State) : KeccakState := Vector.ofFn (words s)

private theorem pack_word (w : UInt64) :
    loadLE (fun j => (w >>> UInt64.ofNat (8 * j.val)).toUInt8) = w := by
  apply UInt64.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro i hi
  have h := congrArg (fun b : UInt8 => b.toBitVec.getLsbD (i%8))
    (loadLE_byte (fun j => (w >>> UInt64.ofNat (8 * j.val)).toUInt8) ⟨i/8, by omega⟩)
  simpa [show i%8 < 8 by omega, show 8 * (i/8) % 64 = 8 * (i/8) by omega,
    show 8 * (i/8) + i%8 = i by omega] using h

private theorem unpack_encode (s : EthLib.Cryptography.Hash.Keccak.State) :
    encode (unpack s) = toStatement s := by
  apply Vector.ext
  intro i hi
  rw [encode, Vector.getElem_ofFn]
  have roundtrip (v : Rust.Words) (j : Fin 25) : words (bytes v) j = v j := by
    simp only [words, pack, bytes, show ∀ b : Fin 8, (8 * j.val + b.val)/8 = j.val by
      intro b; omega, show ∀ b : Fin 8, (8 * j.val + b.val)%8 = b.val by intro b; omega]
    exact pack_word (v j)
  unfold unpack
  rw [roundtrip]
  rfl

private theorem encode_step (s : State) : encode (keccak s) = keccakF1600 (encode s) := by
  have first : encode s = toStatement (project (pack (fun _ : Fin 1 => s)) 0) := by
    rw [← unpack_encode, pack_roundtrip]
  rw [keccak, unpack_encode, toStatement_permute, first]

private def staged (input : Bytes) : State :=
  xorAt (xorAt (update .shake256 keccak initial input).state 74 0x1f) 135 0x80

private theorem staged_byte (input : Bytes) (h : input.length = 74) (j : Fin 200) :
    staged input j = (Keccak.padBlock Keccak.shakePadFirst input).getD j.val 0 := by
  have fits : initial.pos + input.length ≤ rate .shake256 := by simp [initial, h, rate]
  rw [staged, within .shake256 _ _ (by decide) fits]
  have len : (Keccak.padBlock Keccak.shakePadFirst input).length = 136 := by
    simp [Keccak.padBlock, Keccak.rate, h]
  rw [List.getD_eq_getElem?_getD]
  by_cases inRate : j.val < 136
  · rw [List.getElem?_eq_getElem (by omega), Option.getD_some]
    by_cases before : j.val < input.length
    · simp [initial, advance, rate, h, overwrite, xorAt, Keccak.padBlock, Keccak.rate,
        List.getElem_append_left before, show j.val < 74 by omega,
        show j.val ≠ 74 by omega, show j.val ≠ 135 by omega, eq_comm]
    · simp only [Keccak.padBlock, List.getElem_modify,
        List.getElem_append_right (Nat.le_of_not_gt before), List.getElem_replicate]
      simp [initial, advance, rate, h, overwrite, xorAt, Keccak.rate,
        Keccak.padLast, Keccak.shakePadFirst, show ¬ j.val < 74 by omega, eq_comm]
  · rw [List.getElem?_eq_none (by omega)]
    simp [initial, advance, rate, h, overwrite, xorAt, show ¬ j.val < 74 by omega,
      show j.val ≠ 74 by omega, show j.val ≠ 135 by omega]

private theorem absorb (input : Bytes) (h : input.length = 74) :
    encode (finish .shake256 keccak (update .shake256 keccak initial input)) =
      (Keccak.absorbWith (m := Id) keccakF1600 Keccak.shakePadFirst
        (input.length / Keccak.rate) (Vector.replicate 25 0) input).run := by
  have pos : (update .shake256 keccak initial input).pos = 74 := by
    rw [cursor _ _ _ (by decide), h]; rfl
  rw [finish, pos, encode_step, h]
  change keccakF1600 (encode (staged input)) = keccakF1600 (Vector.ofFn fun i : Fin 25 =>
    if i.val < 17 then Keccak.lane (Vector.replicate 25 0) i ^^^
      Keccak.littleEndianLane (Keccak.padBlock Keccak.shakePadFirst input) i
    else Keccak.lane (Vector.replicate 25 0) i)
  apply congrArg keccakF1600
  apply Vector.ext
  intro i hi
  simp only [encode, Vector.getElem_ofFn, words, pack, staged_byte input h]
  have zero : Keccak.lane (Vector.replicate 25 0) i = 0 := by
    simp [Keccak.lane, Array.getD, hi]
  rw [zero]
  split
  · rw [UInt64.zero_xor]
    rfl
  · have pad : (Keccak.padBlock Keccak.shakePadFirst input).length = 136 := by
      simp [Keccak.padBlock, Keccak.rate, h]
    have empty (j : Fin 8) :
        (Keccak.padBlock Keccak.shakePadFirst input).getD (8*i+j.val) 0 = 0 := by
      simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega :
        (Keccak.padBlock Keccak.shakePadFirst input).length ≤ 8*i+j.val)]
    simp only [empty]
    rfl

private theorem rate_byte (s : State) (i : Nat) (hi : i < 136) :
    (Keccak.rateBytes (encode s)).toList[i]'(by simpa) = s ⟨i, by omega⟩ := by
  have inWord : i%8 < 8 := by omega
  have inState : i/8 < 25 := by omega
  have h := congrFun (bytes_words s) ⟨i, by omega⟩
  simp [Keccak.rateBytes, Keccak.wordBytes, Keccak.lane, encode, Array.getD, inState,
    List.getD_eq_getElem?_getD, inWord, bytes] at h ⊢
  exact h

private def blocks (s : State) (n : Nat) :=
  (Keccak.squeezeWith (m := Id) keccakF1600 n (encode s)).run.flatMap Vector.toList

private theorem more (s : State) (n : Nat) :
    blocks s (n+1) = (Keccak.rateBytes (encode s)).toList ++ blocks (keccak s) n := by
  rw [blocks, blocks, encode_step]
  rfl

private theorem squeeze (s : State) (n i : Nat) (hi : i < 136*(n+1)) :
    (blocks s n).getD i 0 = byteAt .shake256 keccak s i := by
  have first (s : State) (n i : Nat) (hi : i < 136) :
      (blocks s n).getD i 0 = byteAt .shake256 keccak s i := by
    have left (xs : Bytes) :
        ((Keccak.rateBytes (encode s)).toList ++ xs).getD i 0 = s ⟨i, by omega⟩ := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simpa),
        List.getElem?_eq_getElem (by simpa), Option.getD_some, rate_byte s i hi]
    simp only [byteAt, rate, Nat.div_eq_of_lt hi, Nat.mod_eq_of_lt hi, block]
    cases n with
    | zero => exact left []
    | succ n => rw [more]; apply left
  induction n generalizing s i with
  | zero => exact first _ 0 _ (by omega)
  | succ n ih =>
    by_cases h : i < 136
    · exact first _ _ _ h
    rw [more, List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega),
      Vector.length_toList, ← List.getD_eq_getElem?_getD]
    rw [ih (keccak s) (i-136) (by omega)]
    have shift (k : Nat) : block keccak (keccak s) k = block keccak s (k+1) := by
      induction k with
      | zero => rfl
      | succ k step => exact congrArg keccak step
    simp only [byteAt, rate, shift, show (i-136)/136+1 = i/136 by omega,
      show (i-136)%136 = i%136 by omega]

/-- All 160-v1 secret streams absorb a 42-byte prefix and a 32-byte seed.
    Squeezing can use arbitrarily many blocks. -/
theorem output_eq (input : Bytes) (h : input.length = 74) (n : Nat) :
    output .shake256 keccak input n =
      (Keccak.shake256With (m := Id) keccakF1600 input n).run.toList := by
  apply List.ext_getElem
  · simp [output]
  intro i hi _
  simp only [output_length] at hi
  simp only [output, List.getElem_map, List.getElem_range, Keccak.shake256With, Id.run,
    Bind.bind, Pure.pure, Vector.getElem_toList, Vector.getElem_ofFn]
  have eq := squeeze (finish .shake256 keccak (update .shake256 keccak initial input))
    ((n-1)/Keccak.rate) i (by unfold Keccak.rate; omega)
  rw [blocks, absorb input h] at eq
  exact eq.symm

private theorem read_slice (input : Bytes) (h : input.length = 74) (k n : Nat) :
    (Xof.read (output .shake256 keccak) ⟨input,k⟩ n).1 =
      (Implementation.Shake256.read keccakF1600 ⟨input,k⟩ n).1 := by
  simp only [Xof.read, Implementation.Shake256.read, output_eq input h]

/-- The optimized cursor and the translated reader describe the same next
    byte, including when the optimized reader awaits a permutation. -/
def Matches (r : Implementation.Shake256.Reader) (a : Absorber) : Prop :=
  r.input.length = 74 ∧ AtOffset .shake256 keccak
    (finish .shake256 keccak (update .shake256 keccak initial r.input)) r.offset a

theorem init (addr : Bytes) (ha : addr.length = 42) (seed : Vector UInt8 32) :
    Matches (Implementation.Shake256.finalize (addr ++ seed.toList))
      (startFast .shake256 addr seed.toList) := by
  rw [start_eq]
  exact ⟨by simp [Implementation.Shake256.finalize, ha], ready_pending _ _ _⟩

theorem next (r : Implementation.Shake256.Reader) (a : Absorber) (h : Matches r a) (n : Nat) :
    let fast := readFast .shake256 a n
    let ref := Implementation.Shake256.read keccakF1600 r n
    fast.1 = ref.1 ∧ Matches ref.2 fast.2 := by
  obtain ⟨input,k⟩ := r
  obtain ⟨len, pos⟩ := h
  dsimp only
  rw [readFast_eq _ _ _ (bounded _ _ _ _ pos), ← read_slice _ len, read_bytes]
  have step := read_eq _ _ _ _ _ pos n
  exact ⟨step.1, len, step.2⟩

def expand (seed : Vector UInt8 32) :=
  let r := startFast Rust.secretMode Rust.secretPrefix seed.toList
  let pk := readFast Rust.secretMode r Rust.secretWidths.1
  let prf := readFast Rust.secretMode pk.2 Rust.secretWidths.2
  (pk.1 ++ prf.1, prf.2)

theorem expansion (seed : Vector UInt8 32) :
    let input := keyPrefix ++ seed.toList
    let out := Implementation.Shake256.read keccakF1600 ⟨input, 0⟩ 52
    (expand seed).1 = out.1 ∧ Matches out.2 (expand seed).2 := by
  simp only [expand, Rust.secretMode, v160_prefix.1, v160_prefix.2.2]
  have len : (keyPrefix ++ seed.toList).length = 74 := by simp [v160_prefix.2.1]
  have steps := stream_law .shake256 keyPrefix seed.toList 20 32
  dsimp only [Rust.clone] at steps
  refine ⟨?_, len, steps.2.2.2⟩
  rw [steps.1, steps.2.1]
  exact (seed_expansion keccak _).trans (read_slice _ len 0 52)

theorem expanded (seed : Vector UInt8 32) :
    (expand seed).1 = (Keccak.shake256With (m := Id) keccakF1600
      (keyPrefix ++ seed.toList) 52).run.toList := by
  simpa only [Implementation.Shake256.read, Nat.zero_add, List.drop_zero] using (expansion seed).1

open SharedShake.Consumers

theorem be32_bytes (x : UInt32) : be32 x = BigEndian.encode 4 x.toNat := by
  rw [BigEndian.encode, show (List.range 4).reverse = [3,2,1,0] by rfl]
  simp only [List.map_cons, List.map_nil, be32, List.cons.injEq, and_true]
  repeat' apply And.intro
  all_goals
    apply UInt8.toNat_inj.mp
    simp [UInt32.toNat_shiftRight, Nat.shiftRight_eq_div_pow]

/-- A consumer passes the 29-byte public seed, layer and tree prefix.
    The remaining fields are the domain, key pair, zero height and index. -/
theorem address_bytes (base : Vector UInt8 29) (domain : UInt8) (key pos : UInt32) :
    address base domain key pos = base.toList ++ BigEndian.encode 1 domain.toNat ++
      BigEndian.encode 4 key.toNat ++ BigEndian.encode 4 0 ++ BigEndian.encode 4 pos.toNat := by
  have tag : BigEndian.encode 1 domain.toNat = [domain] := by
    simp [BigEndian.encode, List.range_succ]
  rw [address, tag, be32_bytes, be32_bytes, be32_bytes]
  rfl

theorem wots (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32) (i : Nat) :
    takeSecret keccak (address base Rust.secretDomains.1 key 0) seed i =
      (Implementation.Shake256.read keccakF1600
        ⟨address base 5 key 0 ++ seed.toList, 20*i⟩ 20).1 := by
  refine (wots_take keccak base key seed i).2.trans (read_slice _ ?_ _ _)
  simp [address, be32]

theorem fors {w : Nat} (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32)
    (trees : Fin w → Fin 17) (counts : Fin w → Nat) (j : Fin w) :
    let pre := fun i => address base Rust.secretDomains.2 key
      ((trees i).val.toUInt32 <<< Rust.secretShape.1.toUInt32)
    let reader := fun i => afterRefills Rust.secretMode keccak
      (start Rust.secretMode keccak (pre i) [seed.toList]) Rust.secretShape.2 (counts i)
    let result := leafRead keccak reader j
    result.1 = (Implementation.Shake256.read keccakF1600
      ⟨address base 6 key ((trees j).val*1024).toUInt32 ++ seed.toList, 20*counts j⟩ 20).1 ∧
    result.2 j = afterRefills Rust.secretMode keccak (start Rust.secretMode keccak
      (pre j) [seed.toList]) Rust.secretShape.2 (counts j + 1) ∧
    ∀ i, i ≠ j → result.2 i = reader i := by
  have step := fors_take keccak base key seed trees counts j
  refine ⟨step.1.trans (read_slice _ ?_ _ _), step.2⟩
  simp [address, be32]

end V160.Production.Reader

module
public import FastKeccak.Contracts
public import Batching.Bytes

@[expose] public section
namespace FastKeccak
open Batching.KeccakModel Batching.Bytes EthLib.Base EthLib.Cryptography.Hash

/-- The local array is fully initialized. Its borrow is confined to the
    immediate intrinsic call. Only values survive that call. -/
abbrev Local := Vector UInt64 4

def layout (lanes : Local) :=
  Keccak.Internal.bytesOfLane lanes[0] ++ Keccak.Internal.bytesOfLane lanes[1] ++
  Keccak.Internal.bytesOfLane lanes[2] ++ Keccak.Internal.bytesOfLane lanes[3]

theorem layout_size (lanes : Local) : (layout lanes).length = 32 := by rfl

theorem layout_byte (lanes : Local) : ∀ j : Fin 4, ∀ k : Fin 8,
    (layout lanes)[j.val * 8 + k.val]? = (Keccak.Internal.bytesOfLane lanes[j])[k.val]? := by
  simp only [Fin.forall_fin_succ]
  repeat' first | rfl | constructor
  all_goals intro i; exact Fin.elim0 i

/-- No alignment hypothesis. The entire access lies within this one local,
    and every byte is backed by the indicated initialized word. -/
theorem access (lanes : Local) (i : Nat) (h : i < 32) :
    i < (layout lanes).length ∧ ∃ b : UInt8, (layout lanes)[i]? = some b ∧
      (Keccak.Internal.bytesOfLane lanes[(⟨i / 8, by omega⟩ : Fin 4)])[i % 8]? = some b := by
  have hi : i < (layout lanes).length := by rwa [layout_size]
  refine ⟨hi, (layout lanes)[i], List.getElem?_eq_getElem hi, ?_⟩
  have eq := layout_byte lanes ⟨i / 8, by omega⟩ ⟨i % 8, by omega⟩
  simp only [Nat.mul_comm _ 8, Nat.div_add_mod] at eq
  rw [← eq, List.getElem?_eq_getElem hi]

/-- The last local is zeroed, filled through the tail and then delimited. -/
def tailByte (m : ByteArray) (k : Nat) : UInt8 :=
  if k < m.size % 8 then byteAtOrZero m (m.size / 8 * 8 + k)
  else if k = m.size % 8 then Rust.suffix else 0

def lanesAt (messages : Fin 4 → ByteArray) (n i : Nat) : Local :=
  if i < n / 8 then
    Vector.ofFn fun j => word (byteAtOrZero (messages Rust.messages[j])) (8*i)
  else if i = n / 8 then
    Vector.ofFn fun j => word (tailByte (messages j)) 0
  else Vector.replicate 4 0

theorem loaded_word (messages : Fin 4 → ByteArray) (n i : Nat) (j : Fin 4)
    (size : (messages j).size = n) :
    (lanesAt messages n i)[j.val] =
      word (staged (byteAtOrZero (messages j)) n Rust.suffix) (8*i) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have whole : (8*i + k/8)/8 = i := by omega
  have low : (8*i + k/8)%8 = k/8 := by omega
  unfold lanesAt
  split
  · next h =>
      have hj : Rust.messages[j.val] = j := lane_order j
      simp [hj, word_bit _ _ _ hk, staged, whole, h]
  · split
    · next h =>
        subst i
        simp [word_bit _ _ _ hk, staged, tailByte, size, whole, low]
    · next h =>
        rw [word_bit _ _ _ hk]
        simp [staged, whole, h, show ¬i < n/8 by omega]

def loaded (messages : Fin 4 → ByteArray) (n : Nat) : State 4 :=
  pack fun j =>
    let s := mix Keccak.State.zero fun i => (lanesAt messages n i)[j.val]
    {s with a16 := s.a16 ||| 0x8000000000000000}

theorem loaded_eq (messages : Fin 4 → ByteArray) (n : Nat) (h : n < Rust.rate)
    (size : ∀ j, (messages j).size = n) :
    loaded messages n = transpose (load ∘ messages) := by
  unfold loaded transpose
  apply congrArg pack
  funext j
  rw [lane_order]
  have hwords : (fun i => (lanesAt messages n i)[j.val]) =
      (fun i => word (staged (byteAtOrZero (messages j)) n Rust.suffix) (8*i)) :=
    funext fun i => loaded_word messages n i j (size j)
  have hz : ∀ i, n ≤ i → byteAtOrZero (messages j) i = 0 := by
    intro i hi
    simp [byteAtOrZero, size, Nat.not_lt.mpr hi]
  have hb : block Keccak.State.zero (byteAtOrZero (messages j)) =
      Keccak.Internal.absorbBlock 136 Keccak.State.zero (Keccak.Internal.laneAt (messages j)) 0 := by
    simpa only [Nat.zero_add] using block_eq Keccak.State.zero (messages j) 0
  rw [hwords, staged_eq _ _ _ hz]
  change (let s := block Keccak.State.zero _
          {s with a16 := s.a16 ||| 0x8000000000000000}) = load (messages j)
  rw [block_marker _ _ _ _ h, hb]
  simp only [load, inputState, size, Rust.rate]

/-- The store to a fresh local writes all four words. Rust copies word
    i of message j to the i-th eight-byte slice of output[j]. -/
def spilled (s : State 4) (i : Fin 4) : Local :=
  Vector.ofFn (s (i.castLE (by decide)))

def copied (s : State 4) (j : Fin 4) : List UInt8 :=
  layout (Vector.ofFn fun i => (spilled s i)[j.val])

theorem copied_byte (s : State 4) (j i : Fin 4) (k : Fin 8) :
    (copied s j)[i.val * 8 + k.val]? = (layout (spilled s i))[j.val * 8 + k.val]? := by
  unfold copied
  rw [layout_byte, layout_byte]
  simp

theorem copied_eq (s : State 4) (j : Fin 4) : copied s j = (store s j).toList := by
  refine Eq.trans ?_ (output_eq (project s j))
  simp [copied, layout, spilled, output, project]

/-- The portable signing helper copies two full words and four bytes
    of the third word, for either portable batch width. -/
theorem portable_node {w : Nat} (messages : Fin w → ByteArray) (j : Fin w)
    (h : (messages j).size < Rust.rate) :
    let s := Batching.KeccakModel.permute (pack (load ∘ messages))
    Keccak.Internal.bytesOfLane (s 0 j) ++ Keccak.Internal.bytesOfLane (s 1 j) ++
      (Keccak.Internal.bytesOfLane (s 2 j)).take (Rust.nodeSize - 16) =
        (Keccak.keccak256 (messages j)).toList.take 20 := by
  rw [← portable_correct messages j h]
  rfl

theorem kernel_bytes (messages : Fin 4 → ByteArray) (n : Nat) (h : n < Rust.rate)
    (size : ∀ j, (messages j).size = n) (j : Fin 4) :
    copied (run (loaded messages n) Rust.schedule) j = (Keccak.keccak256 (messages j)).toList := by
  rw [copied_eq, loaded_eq _ _ h size]
  exact congrArg Vector.toList (short_input messages j (by rw [size]; exact h))

end FastKeccak

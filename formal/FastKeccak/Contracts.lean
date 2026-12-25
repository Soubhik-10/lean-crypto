module
public import FastKeccak.Rust
public import Batching.Constants

@[expose] public section
namespace FastKeccak
open Batching.KeccakModel EthLib.Cryptography.Hash
set_option maxRecDepth 4096
set_option maxHeartbeats 3000000

/-- Ternary logic indexes the immediate with the three operand bits in order. -/
def ternary (imm : Nat) (a b c : Bool) :=
  imm.testBit (4 * a.toNat + 2 * b.toNat + c.toNat)

theorem immediates : ∀ a b c : Bool,
    ternary Rust.truth.1 a b c = xor (xor a b) c ∧
    ternary Rust.truth.2.1 a b c = xor (xor a b) c ∧
    ternary Rust.truth.2.2 a b c = xor a (!b && c) := by decide

theorem identity_rotation (x : UInt64) : Keccak.rotl x 0 = x := by
  simpa [Batching.Constants.rustRotate] using
    (Batching.Constants.rustRotate_eq x 0).symm

theorem constants : Rust.constants = Keccak.RC := by rfl
def offsets : Vector UInt64 25 :=
  Vector.ofFn fun i => Keccak.RHO[(⟨source[i] % 25, Nat.mod_lt _ (by decide)⟩ : Fin 25)]

theorem rotations : Rust.rotations = offsets := by rfl
theorem schedule : Rust.schedule = indices := by decide
theorem lane_order : ∀ j : Fin 4, Rust.messages[j] = j := by decide

/-- The actual unrolled expressions, projected on any one message. -/
theorem fused (s : State 4) (ir : Fin 24) (j : Fin 4) :
    project (Rust.round Rust.rotations Rust.constants[ir] s) j = Keccak.round ir (project s j) := by
  rw [constants, rotations, ← project_round]
  rfl

def run (s : State 4) (order : List (Fin 24)) :=
  order.foldl (fun acc ir => Rust.round Rust.rotations Rust.constants[ir] acc) s

theorem run_project (s : State 4) (order : List (Fin 24)) (j : Fin 4) :
    project (run s order) j =
      order.foldl (fun acc ir => Keccak.round ir acc) (project s j) := by
  induction order generalizing s with
  | nil => rfl
  | cons ir rest ih =>
    change project (run (Rust.round Rust.rotations Rust.constants[ir] s) rest) j = _
    rw [ih, fused]
    rfl

theorem permute (s : State 4) (j : Fin 4) :
    project (run s Rust.schedule) j = Keccak.keccakF (project s j) := by
  rw [run_project, schedule, scalar_rounds]

theorem padding (n i : Nat) (h : n < 136) :
    ((if i = 0 then Rust.suffix else 0) |||
      (if n + i = 8 * Rust.finalWord + 7 then 0x80 else 0)) =
      Keccak.paddingByte 136 n i := by
  unfold Keccak.paddingByte
  rw [Nat.mod_eq_of_lt h]
  simp only [Rust.finalWord, Rust.suffix]
  simp only [show n + i = 8 * 16 + 7 ↔ i + 1 = 136 - n by omega]

def transpose (states : Fin 4 → Keccak.State) : State 4 := fun i j =>
  let s := states Rust.messages[j]
  let words := #v[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10,
    s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21,
    s.a22, s.a23, s.a24]
  words[i]

theorem transpose_project (states : Fin 4 → Keccak.State) (j : Fin 4) :
    project (transpose states) j = states j := by
  change states Rust.messages[j] = _
  rw [lane_order]

/-- The last data byte is zero before padding, even at length 135. -/
theorem high_clear (msg : ByteArray) (hs : msg.size < 136) :
    (Keccak.Internal.laneAt msg 128).toBitVec[63] = false := by
  have zero : EthLib.Base.byteAtOrZero msg (128 + 7) = 0 := by
    simp [EthLib.Base.byteAtOrZero, show ¬128 + 7 < msg.size by omega]
  simp [Keccak.Internal.laneAt,zero,BitVec.getElem_shiftLeft]

theorem final_or (word : UInt64) (h : word.toBitVec[63] = false) :
    word ||| 0x8000000000000000 = word ^^^ 0x8000000000000000 := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getElem_eq
  intro i hi
  by_cases top : i = 63
  · subst i
    simp [h]
  · have clear : (0x8000000000000000#64)[i] = false := by
      change ((1#64 <<< 63)[i]) = false
      rw [BitVec.getElem_shiftLeft]
      simp [show ¬63 ≤ i by omega]
    simp [clear]

private theorem keep_high (s : Keccak.State) (k : Nat) (hk : k < 17)
    (mask : UInt64) (hm : mask.toBitVec[63] = false) (hs : s.a16.toBitVec[63] = false) :
    (s.xorLane k mask).a16.toBitVec[63] = false := by
  match k with
  | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 => exact hs
  | 16 => simp [Keccak.State.xorLane, hs, hm]
  | _ + 17 => omega

def inputState (msg : ByteArray) : Keccak.State :=
  let words := Keccak.Internal.absorbBlock Rust.rate Keccak.State.zero (Keccak.Internal.laneAt msg) 0
  Keccak.Internal.xorBlockByte Rust.rate words msg.size Rust.suffix

def load (msg : ByteArray) : Keccak.State :=
  let s := inputState msg
  {s with a16 := s.a16 ||| 0x8000000000000000}

theorem load_eq (msg : ByteArray) (hs : msg.size < Rust.rate) :
    load msg = Keccak.Internal.xorBlockByte Rust.rate (inputState msg) (8 * Rust.finalWord + 7) 0x80 := by
  have hh : (inputState msg).a16.toBitVec[63] = false := by
    change msg.size < 136 at hs
    unfold inputState Keccak.Internal.xorBlockByte
    rw [ite_eq_left (by unfold Rust.rate; omega)]
    apply keep_high _ _ (by omega)
    · have h : ∀ k : Fin 8, (Rust.suffix.toUInt64 <<< (8 * k.val).toUInt64).toBitVec.getLsbD 63 = false :=
        by decide
      exact h ⟨msg.size % 8, by omega⟩
    · change ((0 : UInt64) ^^^ Keccak.Internal.laneAt msg 128).toBitVec[63] = false
      simp [high_clear msg hs]
  dsimp only [load]
  rw [final_or _ hh]
  rfl

def store (s : State 4) (j : Fin 4) :=
  Keccak.Lanes4.bytes ⟨s 0 j, s 1 j, s 2 j, s 3 j⟩

theorem store_project (s : State 4) (j : Fin 4) :
    store s j = Keccak.Internal.squeeze256 (project s j) := by rfl

def hash (messages : Fin 4 → ByteArray) (j : Fin 4) :=
  store (run (transpose (load ∘ messages)) Rust.schedule) j

theorem short_input (messages : Fin 4 → ByteArray) (j : Fin 4)
    (h : (messages j).size < Rust.rate) :
    hash messages j = Keccak.keccak256 (messages j) := by
  rw [hash, store_project, permute, transpose_project]
  rw [Function.comp_apply,load_eq _ h]
  unfold Keccak.keccak256 Keccak.keccak256With Keccak.keccak256ToLanesWith
    Keccak.Internal.keccak256Read Keccak.Internal.spongeAbsorb Keccak.Internal.stateBeforeLastPermutation
  change (messages j).size < Keccak.RATE_256 at h
  rw [Nat.div_eq_of_lt h, Nat.mod_eq_of_lt h]
  rfl


/-- Componentwise interpretation of the dispatch guard. The detector's
    answer includes OS support for the vector register state. -/
def selected (nodeBytes : Nat) (native detected : Bool) : Bool :=
  nodeBytes == 20 && !native && detected

theorem feature_guard (nodeBytes : Nat) (native detected : Bool) :
    selected nodeBytes native detected = true ↔
      nodeBytes = 20 ∧ native = false ∧ detected = true := by
  simp [selected, and_assoc]

/-- The two-message fallback executes two groups. A four-message fallback
    uses a single group. Both preserve order at the join. -/
theorem fallback_index : ∀ w : Fin 5, w.val = 2 ∨ w.val = 4 → ∀ i : Fin 4,
    i.val / w.val * w.val + i.val % w.val = i.val ∧
    i.val / w.val * w.val + w.val ≤ 4 := by decide

def dispatch (nodeBytes : Nat) (native detected : Bool)
    (messages : Fin 4 → ByteArray) (fallback : Fin 4 → Vector UInt8 32) (j : Fin 4) :=
  if selected nodeBytes native detected then hash messages j else fallback j

theorem dispatch_correct (n : Nat) (native detected : Bool) (messages : Fin 4 → ByteArray)
    (fallback : Fin 4 → Vector UInt8 32) (j : Fin 4)
    (h : (messages j).size < Rust.rate)
    (hf : fallback j = Keccak.keccak256 (messages j)) :
    dispatch n native detected messages fallback j = Keccak.keccak256 (messages j) := by
  unfold dispatch
  split
  · exact short_input messages j h
  · exact hf

/-- Bounds for the reads of complete words, the partial load, and four
    output word stores. Addresses and intrinsic semantics are external. -/
theorem bounds (n word tail out : Nat) (hn : n < Rust.rate)
    (ho : out < 4) :
    (word < n / 8 → 8 * word + 8 ≤ n) ∧ (tail < n % 8 → n / 8 * 8 + tail < n) ∧
    n / 8 < 17 ∧ n % 8 < 8 ∧ (out + 1) * 8 ≤ 32 := by
  unfold Rust.rate at hn
  omega

end FastKeccak

module
public import KeccakStream.Rust
public import Batching.Bytes
public import Batching.Constants

@[expose] public section
namespace KeccakStream
open EthLib.Base EthLib.Cryptography.Hash Keccak Keccak.Internal Batching.Bytes
set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem parameters :
    Rust.rates = (136,136) ∧ Rust.suffix = 1 ∧ Rust.asmSuffix = 1 := by decide

private theorem zero_rotate (x : UInt64) : rotl x 0 = x := by
  simpa [Batching.Constants.rustRotate] using
    (Batching.Constants.rustRotate_eq x 0).symm

theorem round_eq (s : State) (ir : Fin 24) : Rust.step s ir = Keccak.round ir s := by
  unfold Keccak.round rho
  rw [zero_rotate]
  rfl

def permute (s : State) := Batching.KeccakModel.indices.foldl Rust.step s

theorem permute_eq (s : State) : permute s = keccakF s := by
  have h : Rust.step = fun s ir => Keccak.round ir s := funext fun s => funext (round_eq s)
  rw [permute, h]
  exact Batching.KeccakModel.scalar_rounds s

/-- chunks_exact with an explicit start offset and one call per complete chunk. -/
def absorb (f : State → State) (a : Nat → UInt8) : Nat → Nat → State → State
  | 0, _, s => s
  | n+1, base, s => absorb f a n (base+136) (f (block s (fun i => a (base+i))))

theorem chunks (msg : ByteArray) (n base : Nat) (s : State) :
    absorb keccakF (byteAtOrZero msg) n base s =
      Id.run (absorbBlocks (m := Id) (fun t => pure (keccakF t)) 136 (laneAt msg) n base s) := by
  induction n generalizing base s with
  | zero => rfl
  | succ n ih =>
    rw [absorb, block_eq, ih, absorbBlocks]
    rfl

theorem chunks_bounds (len i j : Nat) (hi : i < len / 136) (hj : j < 17) :
    136 * i + 8 * j + 8 ≤ len ∧ 136 * (len / 136) + len % 136 = len ∧ len % 136 < 136 := by
  omega

def remBytes (msg : ByteArray) (i : Nat) := byteAtOrZero msg (136 * (msg.size / 136) + i)

theorem beyond (msg : ByteArray) (i : Nat) (hi : msg.size % 136 ≤ i) :
    remBytes msg i = 0 := by
  simp [remBytes, byteAtOrZero, show ¬136 * (msg.size / 136) + i < msg.size by omega]

def finish (msg : ByteArray) (s : State) : State :=
  let t := block s (staged (remBytes msg) (msg.size % 136) Rust.suffix)
  { t with a16 := t.a16 ^^^ ((1 : UInt64) <<< 63) }

theorem last_block (msg : ByteArray) (s : State) :
    finish msg s = xorBlockByte 136
      (xorBlockByte 136 (absorbBlock 136 s (laneAt msg) (136 * (msg.size / 136)))
        (msg.size % 136) 1) 135 0x80 := by
  dsimp only [finish]
  rw [staged_eq _ _ _ (beyond msg), block_marker _ _ _ _ (by omega), parameters.2.1]
  unfold remBytes
  rw [block_eq]
  rfl

def hash (msg : ByteArray) :=
  let s := absorb permute (byteAtOrZero msg) (msg.size / Rust.rates.1) 0 State.zero
  output (permute (finish msg s))

theorem scalar (msg : ByteArray) : hash msg = (keccak256 msg).toList := by
  have f : permute = keccakF := funext permute_eq
  dsimp only [hash]
  rw [f, parameters.1, chunks, last_block, output_eq]
  rfl

/-- The external routine works in canonical x + 5*y order. It absorbs only
    complete rate blocks, and returns the count of unconsumed bytes. -/
abbrev AbsorbFn := State → (Nat → UInt8) → Nat → Nat → State × Nat

def AssemblyContract (call : AbsorbFn) : Prop :=
  ∀ s bytes len, 136 ≤ len → call s bytes len 136 = (absorb keccakF bytes (len / 136) 0 s, len % 136)

def asmBlock (msg : ByteArray) (rem i : Nat) : UInt8 :=
  let b := if i < rem then byteAtOrZero msg (msg.size - rem + i)
           else if i = rem then Rust.asmSuffix else 0
  if i = 135 then b ||| 0x80 else b

theorem asm_bytes (msg : ByteArray) :
    asmBlock msg (msg.size % 136) = fun i =>
      (remBytes msg i ^^^ marker (msg.size % 136) 1 i) ^^^ marker 135 0x80 i := by
  funext i
  unfold asmBlock marker
  rw [parameters.2.2]
  by_cases lt : i < msg.size % 136
  · have base : msg.size - msg.size % 136 = 136 * (msg.size / 136) := by omega
    simp [lt, base, remBytes, show i ≠ 135 by omega, Nat.ne_of_lt lt]
  · rw [beyond _ _ (by omega)]
    rw [ite_eq_right lt]
    dsimp only
    split <;> split <;> decide

def assembly (call : AbsorbFn) (msg : ByteArray) : List UInt8 :=
  let rate := Rust.rates.2
  let (s,n) := if rate ≤ msg.size then call State.zero (byteAtOrZero msg) msg.size rate
               else (State.zero, msg.size)
  output (call s (asmBlock msg n) rate rate).1

theorem asm_last (call : AbsorbFn) (h : AssemblyContract call) (msg : ByteArray) (s : State) :
    call s (asmBlock msg (msg.size % 136)) 136 136 = (keccakF (finish msg s), 0) := by
  rw [h _ _ 136 (by decide), asm_bytes, last_block]
  change (keccakF (block s _), 0) = _
  simp only [Nat.zero_add]
  rw [block_marker _ _ _ _ (by decide), block_marker _ _ _ _ (by omega)]
  unfold remBytes
  rw [block_eq]

theorem asm_eq (call : AbsorbFn) (h : AssemblyContract call) (msg : ByteArray) :
    assembly call msg = (keccak256 msg).toList := by
  have full : (if 136 ≤ msg.size then call State.zero (byteAtOrZero msg) msg.size 136
               else (State.zero, msg.size)) =
      (absorb keccakF (byteAtOrZero msg) (msg.size / 136) 0 State.zero, msg.size % 136) := by
    split
    · exact h _ _ _ ‹_›
    · next small =>
      rw [Nat.div_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
      rfl
  unfold assembly
  simp only [parameters.1, full, asm_last _ h, ← scalar msg, hash, show permute = keccakF from funext permute_eq]

end KeccakStream

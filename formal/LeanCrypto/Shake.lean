module

public import LeanCrypto.Hash

@[expose] public section
namespace LeanCrypto.Shake

/- FIPS 202, sections 5 and 6.2. The permutation acts on the serialized
   200-byte state, least significant byte of each Keccak word first. -/
inductive Mode where
  | shake128
  | shake256

def rate : Mode → Nat
  | .shake128 => 168
  | .shake256 => 136

abbrev State := Fin 200 → UInt8

/-- Common interface for the SHAKE lane implementation and its DSA consumers. -/
structure Machine (w : Nat) where
  load : (Fin 8 → UInt8) → UInt64
  store : UInt64 → Fin 8 → UInt8
  permute : (Fin w → State) → Fin w → State

structure Contract {w : Nat} (machine : Machine w) (π : State → State) : Prop where
  little : ∀ bytes k, machine.store (machine.load bytes) k = bytes k
  project : ∀ states j, machine.permute states j = π (states j)

def laneWidth (avx2 : Bool) : Nat := if avx2 then 4 else 2

def batchWidth (x86_64 sse2 avx2 : Bool) : Option Nat :=
  if x86_64 && sse2 then some (laneWidth avx2) else none

theorem dispatch (x86_64 sse2 avx2 : Bool) :
    (batchWidth x86_64 sse2 avx2 = none ↔ x86_64 = false ∨ sse2 = false) ∧
    (batchWidth x86_64 sse2 avx2 = some 2 ↔ x86_64 ∧ sse2 ∧ !avx2) ∧
    (batchWidth x86_64 sse2 avx2 = some 4 ↔ x86_64 ∧ sse2 ∧ avx2) := by
  cases x86_64 <;> cases sse2 <;> cases avx2 <;> decide

structure Absorber where
  state : State
  pos : Nat

def initial : Absorber := ⟨fun _ => 0, 0⟩

variable (m : Mode) (permute : State → State)

def xorAt (s : State) (i : Nat) (b : UInt8) : State :=
  fun j => if j.val = i then s j ^^^ b else s j

def push (a : Absorber) (b : UInt8) : Absorber :=
  let s := xorAt a.state a.pos b
  if a.pos + 1 = rate m then ⟨permute s, 0⟩ else ⟨s, a.pos + 1⟩

def update (a : Absorber) (input : Bytes) := input.foldl (push m permute) a

def byte (xs : Bytes) (i : Nat) := xs.getD i 0

/-- Matrix seeds and SLH node inputs fit before the first permutation. -/
theorem short_update (xs : Bytes) (short : xs.length < rate m) :
    update m permute initial xs = ⟨fun i => byte xs i.val, xs.length⟩ := by
  have aux (rev : Bytes) (h : rev.length < rate m) :
      update m permute initial rev.reverse =
        ⟨fun i => byte rev.reverse i.val, rev.reverse.length⟩ := by
    induction rev with
    | nil => simp [update,initial,byte]
    | cons b rev ih =>
      simp only [List.length_cons] at h
      rw [List.reverse_cons, update, List.foldl_append]
      unfold update at ih
      rw [ih (by omega), List.foldl_cons, List.foldl_nil]
      rw [push, ite_eq_right (by simp; omega)]
      simp only [List.length_append, List.length_cons, List.length_nil]
      congr 1
      funext i
      simp only [xorAt,byte,List.getD_eq_getElem?_getD,List.getElem?_append,List.getElem?_singleton]
      by_cases lt : i.val < rev.reverse.length
      · simp only [lt, Nat.ne_of_lt lt, ↓reduceIte]
      · rw [List.getElem?_eq_none (Nat.le_of_not_lt lt)]
        by_cases eq : i.val = rev.reverse.length
        · simp [eq]
        · simp only [lt,eq,show i.val - rev.reverse.length ≠ 0 by omega, ↓reduceIte, Option.getD]
  simpa using aux xs.reverse (by simpa)

theorem cursor (a : Absorber) (h : a.pos < rate m) (input : Bytes) :
    (update m permute a input).pos = (a.pos + input.length) % rate m := by
  induction input generalizing a with
  | nil => exact (Nat.mod_eq_of_lt h).symm
  | cons b bs ih =>
    change (update m permute (push m permute a b) bs).pos = _
    rw [ih (push m permute a b) (by unfold push; split <;> simp <;> omega)]
    simp only [push, List.length_cons]
    split
    · next he =>
      change (0 + bs.length) % rate m = _
      rw [show a.pos + (bs.length + 1) = bs.length + rate m by omega,
        Nat.add_mod_right,Nat.zero_add]
    · simp [Nat.add_assoc,Nat.add_comm 1]

/-- Any partition into updates, also starting at a copied seed state. -/
theorem updates (seed : Absorber) (parts : List Bytes) :
    parts.foldl (update m permute) seed = update m permute seed parts.flatten := by
  induction parts generalizing seed with
  | nil => rfl
  | cons x xs ih => simp only [List.foldl_cons,ih,List.flatten_cons,update,List.foldl_append]

/-- Four domain bits followed by the first padding bit. The last bit can
    share that same byte when only one byte of the rate remains. -/
def padding (pos : Nat) : Bytes :=
  if pos + 1 = rate m then [0x9f] else 0x1f :: List.replicate (rate m - pos - 2) 0 ++ [0x80]

theorem pad_size (pos : Nat) (h : pos < rate m) :
    pos + (padding m pos).length = rate m := by
  unfold padding
  split <;> simp <;> omega

/-- One SHAKE128 matrix input contains a 32-byte seed followed by column
    and row. The SHAKE256 short-node inputs contain a seed, 32-byte
    address and one value. The suffix and final bit occupy distinct bytes. -/
theorem single_block_layout :
    padding .shake128 34 = 0x1f :: List.replicate 132 0 ++ [0x80] ∧
    padding .shake256 64 = 0x1f :: List.replicate 70 0 ++ [0x80] ∧
    padding .shake256 96 = 0x1f :: List.replicate 38 0 ++ [0x80] := by
  simp [padding,rate]

def finish (a : Absorber) : State :=
  permute (xorAt (xorAt a.state a.pos 0x1f) (rate m - 1) 0x80)

private theorem zeros (a : Absorber) (count : Nat) (h : a.pos + count < rate m) :
    update m permute a (List.replicate count 0) = ⟨a.state, a.pos + count⟩ := by
  induction count generalizing a with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ]
    change update m permute (push m permute a 0) _ = _
    have he : push m permute a 0 = ⟨a.state, a.pos+1⟩ := by
      simp only [push,ite_eq_right (by omega : a.pos + 1 ≠ rate m)]
      congr 1
      funext j
      simp [xorAt]
    rw [he,ih _ (by simp; omega)]
    simp [Nat.add_assoc,Nat.add_comm 1]

/-- Direct suffix and final-bit XORs equal absorbing the entire padded tail. -/
theorem finish_eq (a : Absorber) (h : a.pos < rate m) :
    update m permute a (padding m a.pos) = ⟨finish m permute a, 0⟩ := by
  unfold padding
  split
  · next he =>
    have same : xorAt (xorAt a.state a.pos 0x1f) (rate m - 1) 0x80 =
        xorAt a.state a.pos 0x9f := by
      funext j
      rw [← he,Nat.add_sub_cancel]
      simp only [xorAt]
      split <;> simp [UInt8.xor_assoc]
    simp [finish,same,update,push,he]
  · next he =>
    let b : Absorber := ⟨xorAt a.state a.pos 0x1f, a.pos + 1⟩
    have first : push m permute a 0x1f = b := by simp [push,he,b]
    have z := zeros m permute b (rate m - a.pos - 2) (by simp [b]; omega)
    rw [show b.pos + (rate m - a.pos - 2) = rate m - 1 by simp [b]; omega] at z
    simp only [update] at z
    simp only [update,List.foldl_cons,List.foldl_append,first,z,List.foldl_nil]
    simp [push,b,finish,show rate m - 1 + 1 = rate m by omega]

def block {α : Type} (f : α → α) (s : α) : Nat → α
  | 0 => s
  | n+1 => f (block f s n)

def packedBlock {width : Nat} (packed : (Fin width → State) → Fin width → State)
    (states : Fin width → State) (n : Nat) : Vector State width :=
  Vector.ofFn fun lane => block packed states n lane

/-- If one packed permutation projects to independent scalar permutations,
    that property persists across arbitrarily many squeeze blocks. -/
theorem lane_blocks {width : Nat} (packed : (Fin width → State) → Fin width → State)
    (h : ∀ states lane, packed states lane = permute (states lane))
    (states : Fin width → State) (lane : Fin width) (n : Nat) :
    (packedBlock packed states n)[lane.val] = block permute (states lane) n := by
  simp only [packedBlock,Vector.getElem_ofFn]
  induction n with
  | zero => simp [block]
  | succ n ih => simp only [block,h,ih]

def byteAt (s : State) (i : Nat) : UInt8 :=
  block permute s (i / rate m) ⟨i % rate m, by cases m <;> simp [rate] <;> omega⟩

theorem squeeze_order (s : State) (k i : Nat) (hi : i < rate m) :
    byteAt m permute s (rate m * k + i) =
      block permute s k ⟨i, by cases m <;> simp [rate] at hi <;> omega⟩ := by
  have hr : 0 < rate m := by cases m <;> decide
  simp [byteAt,Nat.mul_add_div hr,Nat.mod_eq_of_lt hi,Nat.div_eq_of_lt hi]

def output (input : Bytes) (n : Nat) : Bytes :=
  let s := finish m permute (update m permute initial input)
  (List.range n).map (byteAt m permute s)

theorem output_length (input : Bytes) (n : Nat) :
    (output m permute input n).length = n := by simp [output]

theorem stable {k n : Nat} (h : k ≤ n) (input : Bytes) :
    (output m permute input n).take k = output m permute input k := by
  simp [output,← List.map_take,Nat.min_eq_left h]

/-- A read can start inside any rate block and cross any number of subsequent blocks. -/
theorem read_bytes (r : Xof.Reader) (n : Nat) :
    let s := finish m permute (update m permute initial r.input)
    (Xof.read (output m permute) r n).1 =
      (List.range n).map fun i => byteAt m permute s (r.offset + i) := by
  simp [Xof.read,output,List.range_add,List.map_map,Function.comp_def]

theorem read_append (r : Xof.Reader) (a b : Nat) :
    let read := Xof.read (output m permute)
    (read r a).1 ++ (read (read r a).2 b).1 = (read r (a+b)).1 ∧
      (read (read r a).2 b).2 = (read r (a+b)).2 := by
  dsimp only
  rw [read_bytes,read_bytes,read_bytes,Xof.read_cursor]
  simp [List.range_add,List.map_map,Function.comp_def,Nat.add_assoc,Xof.read]

/-- The XOF reader emits a full rate block on each matrix or noise refill.
    The first output block is the finalized state itself. -/
theorem refill (input : Bytes) (k : Nat) :
    let s := finish m permute (update m permute initial input)
    (Xof.read (output m permute) ⟨input, rate m * k⟩ (rate m)).1 =
      (List.finRange (rate m)).map fun i =>
        block permute s k ⟨i.val, by have h := i.isLt; cases m <;> simp [rate] at h <;> omega⟩ := by
  rw [read_bytes]
  apply List.ext_getElem
  · simp
  · intro i hi _
    simp only [List.length_map,List.length_range] at hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_finRange]
    exact squeeze_order m permute _ k i hi

/-- The 160-v1 expansion consumes the seed and PRF bytes in two reads. -/
theorem seed_expansion (input : Bytes) :
    let read := Xof.read (output .shake256 permute)
    let r := Xof.finalize input
    (read r 20).1 ++ (read (read r 20).2 32).1 = output .shake256 permute input 52 := by
  exact (read_append .shake256 permute (Xof.finalize input) 20 32).1

end LeanCrypto.Shake

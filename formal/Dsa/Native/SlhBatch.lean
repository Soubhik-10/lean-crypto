module
public import Dsa.Native.SlhSchedule
public import Dsa.Native.SlhEngine
public import LeanCrypto.Shake

@[expose] public section
namespace Dsa.Native.Slh.Batch
open LeanCrypto LeanCrypto.Shake

/-- Intrinsics operate on packed words in little-endian order. The
    permutation acts independently on each serialized 200-byte state. -/
structure Machine (w : Nat) where
  load : (Fin 8 → UInt8) → UInt64
  store : UInt64 → Fin 8 → UInt8
  permute : (Fin w → State) → Fin w → State

variable {w n : Nat} (machine : Machine w) (π : State → State)

structure Contract : Prop where
  little : ∀ bytes k, machine.store (machine.load bytes) k = bytes k
  project : ∀ states j, machine.permute states j = π (states j)

def byte (xs : Bytes) (i : Nat) := xs.getD i 0

private theorem short_update (xs : Bytes) (short : xs.length < 136) :
    update .shake256 π initial xs = ⟨fun i => byte xs i.val, xs.length⟩ := by
  have aux (rev : Bytes) (h : rev.length < 136) :
      update .shake256 π initial rev.reverse =
        ⟨fun i => byte rev.reverse i.val, rev.reverse.length⟩ := by
    induction rev with
    | nil =>
      simp [update,initial,byte]
    | cons b rev ih =>
      simp only [List.length_cons] at h
      rw [List.reverse_cons, update, List.foldl_append]
      unfold update at ih
      rw [ih (by omega), List.foldl_cons, List.foldl_nil]
      rw [push, ite_eq_right (by simp [rate]; omega)]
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

def rightBytes (right : Option (Field n)) := (right.map Vector.toList).getD []

def input (seed : Field n) (addr : Address) (left : Field n) (right : Option (Field n)) :=
  seed.toList ++ addr.bytes ++ left.toList ++ rightBytes right

def suffix (n : Nat) (right : Option (Field n)) :=
  2 * (n / 8) + 4 + if right.isSome then n / 8 else 0

theorem layout (size : n = 16 ∨ n = 32) (seed : Field n) (addr : Address)
    (left : Field n) (right : Option (Field n)) :
    (input seed addr left right).length = 8 * suffix n right ∧ suffix n right ≤ 16 ∧
    (suffix n right = 16 ↔ n = 32 ∧ right.isSome) := by
  rcases size with rfl | rfl <;> cases right <;>
    simp [input,rightBytes,suffix,Address.size]

/-- Values assigned to word 16 and the suffix word, observed through
    to_le_bytes. For a 32-byte parent these assignments coincide. -/
def pad (atWord word k : Nat) : UInt8 :=
  if atWord = 16 then
    if word = 16 then if k = 0 then 0x1f else if k = 7 then 0x80 else 0 else 0
  else if word = atWord ∧ k = 0 then 0x1f else if word = 16 ∧ k = 7 then 0x80 else 0

def laneByte (seed : Field n) (addr : Address) (left : Field n) (right : Option (Field n))
    (word k : Nat) : UInt8 :=
  let words := n/8
  if word < words then byte seed.toList (word*8 + k)
  else if word < words+4 then byte addr.bytes ((word-words)*8 + k)
  else if word < 2*words+4 then byte left.toList ((word-(words+4))*8 + k)
  else byte (rightBytes right) ((word-(2*words+4))*8 + k)

theorem lane_byte (size : n = 16 ∨ n = 32) (seed : Field n) (addr : Address)
    (left : Field n) (right : Option (Field n)) (word : Nat) (k : Fin 8) :
    laneByte seed addr left right word k = byte (input seed addr left right) (word*8+k) := by
  have align : n = n/8*8 := by omega
  simp only [laneByte, byte, input, List.getD_eq_getElem?_getD, List.getElem?_append,
    List.length_append, Vector.length_toList, Address.size]
  repeat' first | rfl | omega | split | (congr 3 <;> omega)

def pack (seed : Field n) (addr : Address) (left : Field n) (right : Option (Field n)) : State :=
  fun i =>
    let word := i.val / 8
    let atWord := suffix n right
    if word < atWord then
      machine.store (machine.load (fun k => laneByte seed addr left right word k)) ⟨i.val%8,by omega⟩
    else pad atWord word (i.val%8)

variable (ok : Contract machine π)
include ok

theorem pack_eq (size : n = 16 ∨ n = 32) (seed : Field n) (addr : Address)
    (left : Field n) (right : Option (Field n)) :
    π (pack machine seed addr left right) =
      finish .shake256 π (update .shake256 π initial (input seed addr left right)) := by
  obtain ⟨len,bound,_⟩ := layout size seed addr left right
  rw [short_update _ _ (by omega), finish]
  congr 1
  funext i
  simp only [pack, ok.little, lane_byte size, xorAt, rate, Nat.reduceSub, len,
    Nat.div_add_mod, Nat.mul_comm (i.val / 8) 8]
  by_cases lt : i.val / 8 < suffix n right
  · simp [lt,show i.val ≠ 135 by omega,show i.val ≠ 8 * suffix n right by omega]
  · have zero : byte (input seed addr left right) i.val = 0 := by
      simp [byte,List.getD_eq_getElem?_getD,List.getElem?_eq_none (show
        (input seed addr left right).length ≤ i.val by omega)]
    simp only [ite_eq_right lt, zero, UInt8.zero_xor, pad]
    repeat' first | rfl | omega | split

/-- Output words 0 through n/8-1 are copied to the same message lane. -/
def shortHashes (seed : Field n) (addr : Fin w → Address) (left : Fin w → Field n)
    (right : Option (Fin w → Field n)) (lane : Fin w) : Bytes :=
  let states := fun j => pack machine seed (addr j) (left j) (right.map (· j))
  let out := machine.permute states lane
  (List.range n).map fun i =>
    machine.store (machine.load (fun k => out ⟨(8*(i/8)+k.val)%200, by omega⟩)) ⟨i%8,by omega⟩

theorem short_hashes (size : n = 16 ∨ n = 32)
    (seed : Field n) (addr : Fin w → Address) (left : Fin w → Field n)
    (right : Option (Fin w → Field n)) (lane : Fin w) :
    shortHashes machine seed addr left right lane =
      output .shake256 π (input seed (addr lane) (left lane) (right.map (· lane))) n := by
  simp only [shortHashes, ok.project, ok.little, pack_eq machine π ok size, output]
  apply List.map_congr_left
  intro i hi
  have small := List.mem_range.mp hi
  simp [byteAt, rate, Nat.div_eq_of_lt (show i < 136 by omega), block,
    Nat.div_add_mod, Nat.mod_eq_of_lt (show i < 200 by omega), Nat.mod_eq_of_lt (show i < 136 by omega)]

omit ok in
theorem tails (size : n = 16 ∨ n = 32) (width : w = 2 ∨ w = 4) :
    (2*n+3)%16 = 3 ∧ (2*n+3)%w = (if w=2 then 1 else 3) ∧
    (2*n+3)/16*16 = 2*n := by
  rcases size with rfl | rfl <;> rcases width with rfl | rfl <;> decide

/-- A variant contract exposes both hashes and the ordered results needed
    by the scalar WOTS+ and FORS computations, for either vector width. -/
def Ordered (p : SlhParams) : Prop :=
  ∀ (width : Nat), width = 2 ∨ width = 4 →
    (∀ (m : Machine width) (π : State → State), Contract m π →
      ∀ (seed : Field p.n) (addr : Fin width → Address) (left : Fin width → Field p.n)
        (right : Option (Fin width → Field p.n)) (j : Fin width),
      shortHashes m seed addr left right j =
        output .shake256 π (input seed (addr j) (left j) (right.map (· j))) p.n) ∧
    (∀ (w : Wots (Field p.n)) (msg : Field p.n) (sig : Wire.Path p.n),
      Schedule.recover w width msg.toList sig = w.recover msg.toList sig ∧
      w.finish ((Schedule.positions width (2*p.n+3)).map fun i =>
        (Schedule.signing w i ((digits msg.toList).getD i 0) 15).1) = w.leaf p.n ∧
      ((digits msg.toList).zipIdx.map fun j => (Schedule.signing w j.2 j.1 15).2) =
        (w.sign msg.toList).map some) ∧
    (∀ (f : Fors (Field p.n)) first count target,
      Schedule.group width f first count target =
        ((List.range' first count).map (fun i => f.hash i (f.secret i)),
         if first ≤ target ∧ target < first+count then some (f.secret target) else none)) ∧
    (∀ (f : Fors (Field p.n)) targets rows,
      f.finish (Schedule.groups width f (targets.length / width) (targets.zip rows)) = f.verify targets rows)

omit ok in
theorem ordered (p : SlhParams) (size : p.n = 16 ∨ p.n = 32) : Ordered p := by
  intro width lanes
  refine ⟨fun m π contract => short_hashes m π contract size, ?_,
    Schedule.group_eq width, Schedule.grouped_roots width⟩
  intro w msg sig
  have small : msg.toList.length ≤ 32 := by rw [msg.length_toList]; omega
  have signing := Schedule.leaf_eq w width msg.toList small
  rw [msg.length_toList] at signing
  exact ⟨Schedule.recover_eq w width (by omega) _ small _,signing⟩

end Dsa.Native.Slh.Batch

namespace Dsa.Native
theorem SlhDsaShake128s.batch : Slh.Batch.Ordered RustSlh.SlhDsaShake128s :=
  Slh.Batch.ordered _ (by decide)
theorem SlhDsaShake256s.batch : Slh.Batch.Ordered RustSlh.SlhDsaShake256s :=
  Slh.Batch.ordered _ (by decide)
theorem SlhDsaShake256f.batch : Slh.Batch.Ordered RustSlh.SlhDsaShake256f :=
  Slh.Batch.ordered _ (by decide)
end Dsa.Native

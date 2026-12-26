module

public import NativeSha2.Source

/-! Functional translation of the 16-slot array and round loop in ecdsa/src/sha2.rs.
The generated Source module supplies the Rust expressions, assignments and constants. -/
@[expose] public section
namespace NativeSha2
open LeanCrypto Adapters.Sha2

theorem constants_eq : Source.k = constants := by rfl

theorem step_eq (v : State) (key word : UInt64) :
    Source.step v key word = roundStep v key word := by rfl

theorem wrapping (a b : UInt64) :
    (Source.feed a b).toNat = (a.toNat + b.toNat) % 2^64 := UInt64.toNat_add ..

/-- Rust's from_be_bytes on each complete eight-byte chunk. -/
def readBlock (block : Bytes) :=
  (chunks block Source.loadWidth).map fun bs => (BigEndian.decode bs).toUInt64

theorem read_block (block : Bytes) (h : block.length = 128) :
    (readBlock block).length = 16 ∧ ((readBlock block).map store).flatten = block :=
  load_block block h

abbrev Ring := Nat → UInt64

/-- Only indices masked to [0,15] are observable. The first sixteen rounds
read the initialized slots. Each later round replaces one expired word. -/
def loop (s : State) (input : List UInt64) : Nat → Ring × State
  | 0 => (fun i => input.getD i 0, s)
  | i + 1 =>
    let (w, v) := loop s input i
    let word := Source.scheduled w i
    let next := if i ≥ 16 then fun j => if j = Source.slot i then word else w j else w
    (next, Source.step v (Source.k.getD i 0) word)

def compress (s : State) (block : Bytes) :=
  Vector.zipWith Source.feed s (loop s (readBlock block) Source.k.length).2

private theorem mask (i : Nat) : i &&& 15 = i % 16 :=
  Nat.and_two_pow_sub_one_eq_mod i 4

/-- Before round i the ring retains the initial words or the last sixteen
scheduled words. No two distinct live indices alias the same slot. -/
def Live (ws : List UInt64) (w : Ring) (i : Nat) : Prop :=
  ∀ t, t < max 16 i → i ≤ t + 16 → w (t % 16) = ws.getD t 0

theorem schedule_eq (input : List UInt64) (h : input.length = 16)
    (w : Ring) (i : Nat) (hi : i < 80) (hw : Live (schedule input) w i) :
    Source.scheduled w i = (schedule input).getD i 0 := by
  simp only [Source.scheduled, Source.slot, mask]
  split
  · next later =>
    rw [(schedule_words input h).2.2 i later hi]
    rw [show i % 16 = (i-16) % 16 by omega,
        show (i+1) % 16 = (i-15) % 16 by omega,
        show (i+9) % 16 = (i-7) % 16 by omega,
        show (i+14) % 16 = (i-2) % 16 by omega]
    rw [hw _ (by omega) (by omega), hw _ (by omega) (by omega),
        hw _ (by omega) (by omega), hw _ (by omega) (by omega)]
    unfold nextWord
    rw [UInt64.add_comm, UInt64.add_comm (_ + _) _, UInt64.add_comm _ (Source.small0 _)]
    simp only [UInt64.add_assoc]
    rfl
  · exact hw i (by omega) (by omega)

theorem loop_eq (s : State) (input : List UInt64) (h : input.length = 16)
    (n : Nat) (hn : n ≤ 80) :
    Live (schedule input) (loop s input n).1 n ∧
    (loop s input n).2 = rounds s (schedule input) n := by
  induction n with
  | zero =>
    refine ⟨?_, rfl⟩
    intro t ht _
    have lt : t < 16 := by omega
    change input.getD (t % 16) 0 = _
    simp only [Nat.mod_eq_of_lt lt, List.getD_eq_getElem?_getD]
    rw [← List.getElem?_take_of_lt (l := schedule input) lt, (schedule_words input h).2.1]
  | succ i ih =>
    obtain ⟨live, eq⟩ := ih (by omega)
    have word := schedule_eq input h _ i hn live
    simp only [loop, word]
    constructor
    · intro t upper lower
      simp only [Source.slot, mask]
      split
      · dsimp only
        split
        · rw [show t = i by omega]
        · apply live <;> omega
      · apply live <;> omega
    · rw [step_eq, constants_eq, eq]
      simp only [rounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil]

theorem compress_eq (s : State) (block : Bytes) (h : block.length = 128) :
    compress s block = compressBlock s (words block) := by
  unfold compress
  rw [show Source.k.length = 80 by rfl, (loop_eq s _ (read_block block h).1 80 (by decide)).2]
  rfl

end NativeSha2

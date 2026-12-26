module

public import SharedShake.Rust
public import Batching.Keccak

@[expose] public section
namespace SharedShake
open LeanCrypto LeanCrypto.Shake EthLib.Cryptography.Hash

theorem parameters (m : Mode) :
    Rust.rateIn m = rate m ∧ Rust.rateOut m = rate m ∧ Rust.steps = (1, 8, 1, 8) := by
  cases m <;> decide

theorem padding_masks :
    Rust.suffix = (0x1f : UInt8).toUInt64 ∧ Rust.marker = 0x8000000000000000 := by decide

theorem permutation_tables :
    Rust.rounds = Keccak.RC.toList ∧ Rust.rotations = Keccak.RHO.toList := by decide

/-- The fused permutation model uses the inverse of scalar.rs's destination index. -/
theorem lane_order : ∀ i : Fin 25,
    let x := i.val % 5
    let y := i.val / 5
    Batching.KeccakModel.source[Rust.destination x y]' (by unfold Rust.destination; omega) = i.val := by
  decide

/-- Least significant byte first, matching the shift and truncation in read. -/
def bytes (s : Rust.Words) : State := fun i =>
  (s ⟨i.val / 8, by omega⟩ >>> UInt64.ofNat (8 * (i.val % 8))).toUInt8

private theorem selectShift (b : UInt8) (i j : Fin 8) :
    (b.toUInt64 <<< UInt64.ofNat (8 * i.val) >>> UInt64.ofNat (8 * j.val)).toUInt8 =
      if j = i then b else 0 := by
  apply UInt8.toBitVec_inj.1
  apply BitVec.eq_of_getLsbD_eq
  intro k hk
  have rem (i : Fin 8) : 8 * i.val % 64 = 8 * i.val := Nat.mod_eq_of_lt (by omega)
  by_cases eq : j = i
  · subst j
    simp [hk, rem, show 8 * i.val + k < 64 by omega]
  · by_cases lt : j.val < i.val
    · simp [hk, rem, eq, show 8 * j.val + k < 8 * i.val by omega]
    · simp [hk, rem, eq, BitVec.getLsbD_of_ge b.toBitVec _
        (show 8 ≤ 8 * j.val + k - 8 * i.val by omega)]

def loadLE (b : Fin 8 → UInt8) : UInt64 :=
  (List.finRange 8).foldl (fun x i => x ||| (b i).toUInt64 <<< UInt64.ofNat (8 * i.val)) 0

theorem loadLE_byte (b : Fin 8 → UInt8) (j : Fin 8) :
    (loadLE b >>> UInt64.ofNat (8 * j.val)).toUInt8 = b j := by
  let readByte := fun x : UInt64 => (x >>> UInt64.ofNat (8 * j.val)).toUInt8
  have fold (xs : List (Fin 8)) (x : UInt64) :
      readByte (xs.foldl (fun a i => a ||| (b i).toUInt64 <<< UInt64.ofNat (8 * i.val)) x) =
        if j ∈ xs then readByte x ||| b j else readByte x := by
    induction xs generalizing x with
    | nil => simp
    | cons i xs ih =>
      rw [List.foldl_cons, ih]
      simp only [readByte, UInt64.shiftRight_or, UInt64.toUInt8_or, selectShift]
      by_cases eq : j = i
      · subst i
        simp [UInt8.or_assoc]
      · simp [eq]
  simpa [readByte, loadLE] using fold (List.finRange 8) 0

/-- An aligned word XOR places exactly eight bytes in one lane, in order. -/
theorem xor_word (s : Rust.Words) (lane : Fin 25) (b : Fin 8 → UInt8) (i : Fin 200) :
    bytes (Rust.xorLane s lane.val (loadLE b)) i =
      if i.val / 8 = lane.val then bytes s i ^^^ b ⟨i.val % 8, by omega⟩ else bytes s i := by
  simp only [bytes, Rust.xorLane]
  split
  · rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor, loadLE_byte b ⟨i.val % 8, by omega⟩]
  · rfl

/-- Pack one message per component, in little-endian lane order. -/
def pack {w : Nat} (states : Fin w → State) : Batching.KeccakModel.State w :=
  fun lane j => loadLE fun b => states j ⟨8 * lane.val + b.val, by omega⟩

def unpack (s : Keccak.State) : State :=
  let words := #v[s.a0, s.a1, s.a2, s.a3, s.a4, s.a5, s.a6, s.a7, s.a8, s.a9, s.a10,
    s.a11, s.a12, s.a13, s.a14, s.a15, s.a16, s.a17, s.a18, s.a19, s.a20, s.a21,
    s.a22, s.a23, s.a24]
  bytes fun i => words[i]

open Batching.KeccakModel (project)

private theorem unpack_project {w : Nat} (s : Batching.KeccakModel.State w) (j : Fin w) :
    unpack (project s j) = bytes (fun lane => s lane j) := by
  dsimp only [unpack]
  apply congrArg bytes
  funext i
  revert i
  repeat' refine Fin.forall_fin_succ.mpr ⟨rfl, ?_⟩
  intro i
  exact Fin.elim0 i

theorem pack_roundtrip {w : Nat} (states : Fin w → State) (j : Fin w) :
    unpack (project (pack states) j) = states j := by
  rw [unpack_project]
  funext i
  unfold bytes pack
  rw [loadLE_byte _ ⟨i.val % 8, by omega⟩]
  congr 1
  exact Fin.ext (Nat.div_add_mod i.val 8)

def keccak (s : State) : State :=
  unpack (Keccak.keccakF (project (pack (fun _ : Fin 1 => s)) 0))

def packed {w : Nat} (s : Fin w → State) (lane : Fin w) : State :=
  unpack (project (Batching.KeccakModel.permute (pack s)) lane)

/-- Specialize the independent-lane squeeze law to the existing Keccak model.
    This requires componentwise SIMD operations on any hardware realization. -/
theorem packed_squeeze {w : Nat} (states : Fin w → State) (lane : Fin w) (n : Nat) :
    (packedBlock packed states n)[lane.val] = block keccak (states lane) n := by
  apply lane_blocks
  intro s i
  rw [packed, Batching.KeccakModel.project_permute]
  rfl

theorem xor_byte (s : Rust.Words) (pos : Nat) (b : UInt8) :
    bytes (Rust.xorLane s (pos / 8) (b.toUInt64 <<< UInt64.ofNat (8 * (pos % 8)))) =
      xorAt (bytes s) pos b := by
  funext i
  simp only [bytes, Rust.xorLane, xorAt]
  split
  · next h =>
    rw [UInt64.shiftRight_xor, UInt64.toUInt8_xor,
      selectShift b ⟨pos % 8, by omega⟩ ⟨i.val % 8, by omega⟩]
    simp only [Fin.ext_iff]
    split <;> split <;> first | rfl | omega | simp
  · rw [ite_eq_right (by omega : i.val ≠ pos)]

variable (m : Mode) (π : State → State)

/-- Rust leaves the two XORs unpermuted until the first nonempty read. -/
def pending (a : Absorber) : Absorber :=
  ⟨xorAt (xorAt a.state a.pos 0x1f) (rate m - 1) 0x80, rate m⟩

theorem finalize_eq (s : Rust.Words) (pos : Nat) (h : pos < rate m) :
    let result := Rust.finalize m s pos
    pos / 8 < 25 ∧ Rust.rateIn m / 8 - 1 < 25 ∧
      (⟨bytes result.1, result.2⟩ : Absorber) = pending m ⟨bytes s, pos⟩ := by
  have lane : rate m / 8 - 1 = (rate m - 1) / 8 := by cases m <;> decide
  have marker : (0x8000000000000000 : UInt64) =
      (0x80 : UInt8).toUInt64 <<< UInt64.ofNat (8 * ((rate m - 1) % 8)) := by cases m <;> decide
  simp only [Rust.finalize, (parameters m).1, padding_masks.1, padding_masks.2, marker, lane,
    xor_byte, pending]
  cases m <;> simp [rate] at * <;> omega

/-- Move a deferred permutation to just before the next output byte. -/
def ready (r : Absorber) : Absorber :=
  if r.pos = Rust.rateOut m then ⟨π r.state, 0⟩ else r

/-- The ready state names the block and byte of the next unread output. -/
def AtOffset (s : State) (k : Nat) (r : Absorber) : Prop :=
  let a := ready m π r
  ∃ n, k = rate m * n + a.pos ∧ a.pos < rate m ∧ a.state = block π s n

theorem ready_pending (a : Absorber) :
    AtOffset m π (finish m π a) 0 (pending m a) := by
  refine ⟨0, ?_⟩
  simp [pending, ready, (parameters m).2.1, block, finish]
  cases m <;> decide

/-- The bytewise summary of the reader leaves the cursor at RATE on an exact
    block boundary. The zero case neither advances nor forces a permutation. -/
def read (r : Absorber) : Nat → Bytes × Absorber
  | 0 => ([], r)
  | n + 1 =>
    let a := ready m π r
    let tail := read ⟨a.state, a.pos + Rust.steps.2.2.1⟩ n
    (a.state ⟨a.pos % 200, by omega⟩ :: tail.1, tail.2)

theorem read_eq (s : State) (k : Nat) (r : Absorber) (hr : AtOffset m π s k r) (n : Nat) :
    (read m π r n).1 = (List.range n).map (fun i => byteAt m π s (k + i)) ∧
      AtOffset m π s (k + n) (read m π r n).2 := by
  induction n generalizing k r with
  | zero => exact ⟨rfl, hr⟩
  | succ n ih =>
    let a := ready m π r
    obtain ⟨j, hk, hp, hs⟩ := hr
    change k = rate m * j + a.pos at hk
    change a.pos < rate m at hp
    change a.state = block π s j at hs
    have hsize : a.pos < 200 := by cases m <;> simp [rate] at hp <;> omega
    have first : a.state ⟨a.pos % 200, by omega⟩ = byteAt m π s k := by
      rw [hk, squeeze_order m π s j a.pos hp, hs]
      simp [Nat.mod_eq_of_lt hsize]
    let next : Absorber := ⟨a.state, a.pos + 1⟩
    have step : AtOffset m π s (k + 1) next := by
      simp only [AtOffset, ready, next, (parameters m).2.1]
      split
      · refine ⟨j + 1, ?_⟩
        simp [block, hs, Nat.mul_succ]
        omega
      · exact ⟨j, by simp; omega, by simp; omega, hs⟩
    obtain ⟨tail, ht⟩ := ih _ _ step
    simp only [read, (parameters m).2.2, List.range_succ_eq_map, List.map_cons,
      List.map_map, Function.comp_def, Nat.add_zero]
    change a.state _ :: (read m π next n).1 = _ ∧ AtOffset m π s _ (read m π next n).2
    rw [first, tail, show k + (n + 1) = k + 1 + n by omega]
    exact ⟨by simp [Nat.add_assoc, Nat.add_comm 1], ht⟩

/-- Bytewise summary of the inner XOR loop. Splitting into individual bytes
    or aligned eight-byte chunks preserves the same result. -/
def absorb (a : Absorber) (xs : Bytes) : Absorber :=
  xs.foldl (fun t b =>
    let state := xorAt t.state t.pos b
    let pos := t.pos + Rust.steps.1
    if pos = Rust.rateIn m then ⟨π state, 0⟩ else ⟨state, pos⟩) a

theorem absorb_eq : absorb m π = update m π := by
  funext a xs
  simp only [absorb, (parameters m).1, (parameters m).2.2]
  rfl

theorem absorb_parts (seed : Absorber) (parts : List Bytes) :
    parts.foldl (absorb m π) (Rust.clone seed) = update m π seed parts.flatten := by
  rw [absorb_eq]
  exact updates m π seed parts

def start (seed : Bytes) (parts : List Bytes) : Absorber :=
  let saved := absorb m π Rust.empty seed
  let a := parts.foldl (absorb m π) (Rust.clone saved)
  let words : Rust.Words := fun lane => pack (fun _ : Fin 1 => a.state) lane 0
  let result := Rust.finalize m words a.pos
  ⟨bytes result.1, result.2⟩

/-- Copy an absorbed prefix, append more inputs and make two reads. This also
    identifies the cursor for every subsequent read, including an empty one. -/
theorem stream (seed : Bytes) (parts : List Bytes) (a b : Nat) :
    let input := seed ++ parts.flatten
    let r := start m π seed parts
    let fst := read m π r a
    let snd := read m π fst.2 b
    fst.1 = output m π input a ∧
    snd.1 = (Xof.read (output m π) ⟨input, a⟩ b).1 ∧
    AtOffset m π (finish m π (update m π initial input)) (a + b) snd.2 := by
  have h : start m π seed parts =
      pending m (update m π initial (seed ++ parts.flatten)) := by
    dsimp only [start]
    rw [absorb_parts]
    have input : update m π (absorb m π Rust.empty seed) parts.flatten =
        update m π initial (seed ++ parts.flatten) := by
      simp only [absorb_eq, update, List.foldl_append]
      rfl
    rw [input]
    let a := update m π initial (seed ++ parts.flatten)
    have valid : a.pos < rate m := by
      have hr : 0 < rate m := by cases m <;> decide
      dsimp only [a]
      rw [cursor m π initial hr]
      exact Nat.mod_lt _ hr
    have bridge := pack_roundtrip (fun _ : Fin 1 => a.state) 0
    rw [unpack_project] at bridge
    rw [(finalize_eq m _ a.pos valid).2.2, bridge]
  dsimp only
  rw [h]
  obtain ⟨first, next⟩ := read_eq m π _ _ _ (ready_pending m π
    (update m π initial (seed ++ parts.flatten))) a
  rw [Nat.zero_add] at next
  obtain ⟨second, last⟩ := read_eq m π _ _ _ next b
  rw [read_bytes]
  exact ⟨by simpa [output] using first, second, last⟩

/-- Advance the same reader once per completed sampling-loop iteration. -/
def afterRefills (r : Absorber) (size : Nat) : Nat → Absorber
  | 0 => r
  | k+1 => (read m π (afterRefills r size k) size).2

/-- At iteration k, including rejected trials, the reader is exactly past
    the initial prefix and k complete reads. -/
theorem read_offset (pre seed : Bytes) (skip size k : Nat) :
    let r := start m π pre [seed]
    let after := (read m π r skip).2
    (read m π (afterRefills m π after size k) size).1 =
      (Xof.read (output m π) ⟨pre ++ seed, skip + size*k⟩ size).1 := by
  let r := start m π pre [seed]
  let after := (read m π r skip).2
  let state := finish m π (update m π initial (pre ++ seed))
  have pos : AtOffset m π state (skip + size*k)
      (afterRefills m π after size k) := by
    induction k with
    | zero => simpa [state, afterRefills, after, r, read] using
        (stream m π pre [seed] skip 0).2.2
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc, afterRefills]
      exact (read_eq m π _ _ _ ih size).2
  dsimp only
  rw [read_bytes]
  exact (read_eq m π _ _ _ pos size).1

theorem refill_eq (input suffix : Bytes) (size k : Nat) :
    let r := start m π input [suffix]
    (read m π (afterRefills m π r size k) size).1 =
      (Xof.read (output m π) ⟨input ++ suffix, size * k⟩ size).1 := by
  simpa only [read, Nat.zero_add] using read_offset m π input suffix 0 size k

theorem matrix_order (row col : UInt8) : Rust.matrixSuffix row col = [col, row] := by rfl

/-- Each scalar ML call reads the next rate block. The row and column
arguments have the opposite order in the matrix update. -/
theorem ml_refills (rho : Vector UInt8 32) (row col : UInt8) (seed : Vector UInt8 64)
    (nonce : UInt16) (k : Nat) :
    let refillAt := fun mode input suffix size =>
      let r := start mode π input [suffix]
      (read mode π (afterRefills mode π r size k) size).1
    refillAt Rust.matrixMode rho.toList (Rust.matrixSuffix row col) Rust.matrixBlock =
      (Xof.read (output .shake128 π) ⟨rho.toList ++ [col, row], 168 * k⟩ 168).1 ∧
    refillAt Rust.etaMode seed.toList (Rust.etaSuffix nonce) Rust.etaBlock =
      (Xof.read (output .shake256 π)
        ⟨seed.toList ++ [nonce.toUInt8, (nonce >>> 8).toUInt8], 136 * k⟩ 136).1 := by
  constructor
  · simpa [Rust.matrixMode, matrix_order, Rust.matrixBlock] using
      refill_eq .shake128 π rho.toList [col, row] 168 k
  · simpa [Rust.etaMode, Rust.etaSuffix, Rust.etaBlock] using
      refill_eq .shake256 π seed.toList [nonce.toUInt8, (nonce >>> 8).toUInt8] 136 k

/-- Each scalar SLH node or parent continues a clone of the public-seed state. -/
theorem slh_node {n : Nat} (seed : Vector UInt8 n) (addr : Vector UInt8 32) (value : Bytes) :
    let args := Rust.nodeInputs addr.toList value
    (read Rust.slhMode π (start Rust.slhMode π seed.toList args) n).1 =
      output .shake256 π (seed.toList ++ addr.toList ++ value) n := by
  simpa [Rust.slhMode, Rust.nodeInputs] using
    (stream .shake256 π seed.toList [addr.toList, value] n 0).1

theorem slh_parent {n : Nat} (seed : Vector UInt8 n) (addr : Vector UInt8 32)
    (left right : Bytes) :
    let args := Rust.parentInputs addr.toList left right
    (read Rust.slhMode π (start Rust.slhMode π seed.toList args) n).1 =
      output .shake256 π (seed.toList ++ addr.toList ++ left ++ right) n := by
  simpa [Rust.slhMode, Rust.parentInputs] using
    (stream .shake256 π seed.toList [addr.toList, left, right] n 0).1

/-- The 20-byte public seed field carries the tag and kept height. The
22-byte compressed address selects domain 9 with all remaining fields zero. -/
def keyPrefix : Bytes :=
  "leanSPHINCS".toList.map (fun c => c.toNat.toUInt8) ++
    List.replicate 8 0 ++ [10] ++ List.replicate 9 0 ++ [9] ++ List.replicate 12 0

theorem v160_prefix : Rust.secretPrefix = keyPrefix ∧ keyPrefix.length = 42 ∧
    Rust.secretWidths = (20, 32) := by decide

theorem v160_secrets (seed : Vector UInt8 32) :
    let r := start Rust.secretMode π Rust.secretPrefix [seed.toList]
    let pk := read Rust.secretMode π r Rust.secretWidths.1
    let prf := read Rust.secretMode π pk.2 Rust.secretWidths.2
    pk.1 = output .shake256 π (keyPrefix ++ seed.toList) 20 ∧
    pk.1 ++ prf.1 = output .shake256 π (keyPrefix ++ seed.toList) 52 := by
  simp only [Rust.secretMode, v160_prefix.1, v160_prefix.2.2]
  have h := stream .shake256 π keyPrefix [seed.toList] 20 32
  rw [h.2.1, h.1]
  exact ⟨by simp, by simpa [Xof.finalize, Xof.read] using seed_expansion π (keyPrefix ++ seed.toList)⟩

end SharedShake

namespace SharedShake.Consumers
open LeanCrypto LeanCrypto.Shake
variable (π : State → State)

/-- A fresh output buffer, filled by the reader after the listed updates. -/
def digest (first : Bytes) (parts : List Bytes) (n : Nat) :=
  (read .shake256 π (start .shake256 π first parts) n).1

theorem digest_eq (first : Bytes) (parts : List Bytes) (n : Nat) :
    digest π first parts n = output .shake256 π (first ++ parts.flatten) n :=
  (stream .shake256 π first parts n 0).1

/-- K, L, mask bytes, packed bytes per row and challenge bytes. -/
def sizes (large : Bool) :=
  let (k,l,p,g,c) := Rust.mlProfile large
  (k,l,32 * (p+1),256 * (((8380417-1)/(2*g)-1).log2 + 1) / 8,c)

theorem profiles :
    sizes false = (4,4,576,192,32) ∧ sizes true = (6,5,640,128,48) := by decide

theorem ml_seed (large : Bool) (seed : Vector UInt8 32) (pk : Bytes) :
    let (k,l,_,_,_) := sizes large
    let full := digest π seed.toList [[k.toUInt8, l.toUInt8]] 128
    let rho := full.take 32
    let rest := full.drop 32
    let expanded := output .shake256 π (seed.toList ++ [k.toUInt8, l.toUInt8]) 128
    rho = expanded.take 32 ∧ rest.take 64 = (expanded.drop 32).take 64 ∧
    rest.drop 64 = expanded.drop 96 ∧ digest π pk [] 64 = output .shake256 π pk 64 := by
  simp [digest_eq]

theorem ml_message (tr : Vector UInt8 64) (ctx msg : Bytes) (h : ctx.length < 256)
    (key random : Vector UInt8 32) :
    let mu := digest π [] (Rust.muArgs tr.toList ctx msg) 64
    let expected := output .shake256 π (tr.toList ++ [0,ctx.length.toUInt8] ++ ctx ++ msg) 64
    ctx.length.toUInt8.toNat = ctx.length ∧ mu = expected ∧
      digest π [] (Rust.maskArgs key.toList random.toList mu) 64 =
        output .shake256 π (key.toList ++ random.toList ++ expected) 64 := by
  simp [digest_eq, Rust.muArgs, Rust.maskArgs, Nat.mod_eq_of_lt h]

theorem ml_mask (large : Bool) (seed : Vector UInt8 64) (nonce : UInt16) :
    let width := (sizes large).2.2.1
    digest π seed.toList [Rust.etaSuffix nonce] width = output .shake256 π
      (seed.toList ++ [nonce.toUInt8, (nonce >>> 8).toUInt8]) (if large then 640 else 576) := by
  cases large <;> simp [digest_eq, profiles.1, profiles.2, Rust.etaSuffix]

/-- Both the candidate and the reconstructed rows enter the challenge
    hash in increasing order. The packed rows are inputs to this theorem. -/
theorem ml_rows (large : Bool) (mu : Vector UInt8 64)
    (rows : Vector (Vector UInt8 (sizes large).2.2.2.1) (sizes large).1) :
    let data := rows.toList.map Vector.toList
    digest π mu.toList data (sizes large).2.2.2.2 =
      output .shake256 π (mu.toList ++ data.flatten) (if large then 48 else 32) := by
  dsimp only
  rw [digest_eq]
  cases large <;> rfl

theorem ml_challenge (seed : Bytes) (k : Nat) :
    let r := start .shake256 π [] [seed]
    let signs := read .shake256 π r 8
    signs.1 = output .shake256 π seed 8 ∧
      (read .shake256 π (afterRefills .shake256 π signs.2 1 k) 1).1 =
        (Xof.read (output .shake256 π) ⟨seed, 8+k⟩ 1).1 := by
  exact ⟨by simpa using (stream .shake256 π [] [seed] 8 0).1,
    by simpa using read_offset .shake256 π [] seed 8 1 k⟩

def slhSizes := Rust.slhProfiles.map fun (n,d,h,t,b) =>
  (n, (t*b+7)/8 + ((d-1)*h+7)/8 + (h+7)/8)

theorem slh_profiles : slhSizes = [(16,30),(32,47),(32,49)] ∧
    Rust.slhDomains = (1,4) := by decide

def pureMessage (first second msg ctx : Bytes) (n : Nat) :=
  digest π first [second, [0, ctx.length.toUInt8], ctx, msg] n

theorem slh_message {n : Nat} (prf random : Vector UInt8 n) (pk : Vector UInt8 (2*n))
    (msg ctx : Bytes) (h : ctx.length ≤ 255) (size : Nat) :
    let framed := [0, ctx.length.toUInt8] ++ ctx ++ msg
    let r := pureMessage π prf.toList random.toList msg ctx n
    ctx.length.toUInt8.toNat = ctx.length ∧
    r = output .shake256 π (prf.toList ++ random.toList ++ framed) n ∧
    pureMessage π r pk.toList msg ctx size =
      output .shake256 π (r ++ pk.toList ++ framed) size := by
  simp [pureMessage, digest_eq, Nat.mod_eq_of_lt (show ctx.length < 256 by omega)]

def be32 (v : UInt32) : Bytes :=
  [(v >>> 24).toUInt8, (v >>> 16).toUInt8, (v >>> 8).toUInt8, v.toUInt8]

/-- Groups are the completed WOTS+ chains or FORS roots in lane order.
    The public seed is cloned before the domain and key pair are added. -/
def compress {n : Nat} (seed : Vector UInt8 n) (tree : Vector UInt8 16)
    (kind key : UInt32) (groups : List (List Bytes)) (tail : List Bytes) :=
  let address := tree.toList ++ be32 kind ++ be32 key ++ List.replicate 8 0
  digest π seed.toList (address :: (groups.map List.flatten ++ tail)) n

theorem slh_compress {n : Nat} (seed : Vector UInt8 n) (tree : Vector UInt8 16)
    (key : UInt32) (groups : List (List Bytes)) (tail : List Bytes) :
    let expected := fun kind => output .shake256 π
      (seed.toList ++ tree.toList ++ be32 kind ++ be32 key ++ List.replicate 8 0 ++
       (groups.flatten ++ tail).flatten) n
    compress π seed tree Rust.slhDomains.1 key groups tail = expected 1 ∧
    compress π seed tree Rust.slhDomains.2 key groups tail = expected 4 := by
  have order : (groups.map List.flatten).flatten = groups.flatten.flatten := by
    induction groups <;> simp_all
  simp [compress, digest_eq, order, slh_profiles.2]

def address (base : Vector UInt8 29) (tag : UInt8) (key pos : UInt32) :=
  base.toList ++ [tag] ++ be32 key ++ be32 0 ++ be32 pos

theorem secret_params :
    Rust.secretDomains = (5,6) ∧ Rust.secretShape = (10,20) ∧
    ∀ i : Fin 17, (i.val.toUInt32 <<< 10) = (i.val*1024).toUInt32 := by decide

def takeSecret (addr : Bytes) (seed : Vector UInt8 32) (k : Nat) :=
  let r := start Rust.secretMode π addr [seed.toList]
  let n := Rust.secretShape.2
  (read Rust.secretMode π (afterRefills Rust.secretMode π r n k) n).1

theorem wots_take (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32) (k : Nat) :
    let addr := address base Rust.secretDomains.1 key 0
    addr.length = 42 ∧ takeSecret π addr seed k = (Xof.read (output .shake256 π)
      ⟨address base 5 key 0 ++ seed.toList, 20*k⟩ 20).1 := by
  constructor
  · simp [address, be32]
  · simp only [takeSecret, secret_params.1, secret_params.2.1, Rust.secretMode]
    exact refill_eq .shake256 π _ _ _ _

/-- Each lane owns its reader. Taking a leaf in one tree advances only
    its corresponding cursor, even if the read crosses a rate boundary. -/
def leafRead {w : Nat} (rs : Fin w → Absorber) (j : Fin w) :=
  let next := read Rust.secretMode π (rs j) Rust.secretShape.2
  (next.1, fun i => if i = j then next.2 else rs i)

theorem fors_take {w : Nat} (base : Vector UInt8 29) (key : UInt32)
    (seed : Vector UInt8 32) (trees : Fin w → Fin 17) (counts : Fin w → Nat) (j : Fin w) :
    let pre := fun i => address base Rust.secretDomains.2 key
      ((trees i).val.toUInt32 <<< Rust.secretShape.1.toUInt32)
    let reader := fun i => afterRefills Rust.secretMode π
      (start Rust.secretMode π (pre i) [seed.toList]) Rust.secretShape.2 (counts i)
    let result := leafRead π reader j
    result.1 = (Xof.read (output .shake256 π)
      ⟨address base 6 key ((trees j).val*1024).toUInt32 ++ seed.toList, 20*counts j⟩ 20).1 ∧
    result.2 j = afterRefills Rust.secretMode π (start Rust.secretMode π (pre j) [seed.toList])
      Rust.secretShape.2 (counts j + 1) ∧
    ∀ i, i ≠ j → result.2 i = reader i := by
  dsimp only [leafRead]
  refine ⟨?_, by simp [afterRefills], fun i h => by simp [h]⟩
  simp only [Rust.secretMode, secret_params.1, secret_params.2.1,
    show (10 : Nat).toUInt32 = 10 by decide, secret_params.2.2]
  exact refill_eq .shake256 π _ _ _ _

end SharedShake.Consumers

module

public import Dsa.Native.MlWire
public import Dsa.Native.MlArithmetic
public import Dsa.Native.RustMl
public import Dsa.Native.MlRoundtrip

@[expose] public section
namespace Dsa.Native.MlSampling

open Dsa.Ml.Arithmetic MlWire

/-- The next write index is the length of the accepted prefix. -/
def fill {α : Type} (accept : α → Option Nat) (out : List Nat) : List α → List Nat
  | [] => out
  | x :: xs =>
    if out.length = 256 then out else
    match accept x with
    | none => fill accept out xs
    | some v => fill accept (out ++ [v]) xs

private theorem block {α : Type} (f : α → Option Nat) (out : List Nat) (xs : List α)
    (size : out.length ≤ 256) :
    fill f out xs = (out ++ xs.filterMap f).take 256 := by
  induction xs generalizing out with
  | nil => simp [fill, List.take_of_length_le size]
  | cons x xs ih =>
    rw [fill]
    split
    · rename_i full
      rw [List.take_append_of_le_length (by omega), List.take_of_length_le size]
    · cases hx : f x with
      | none => simpa only [List.filterMap_cons_none hx] using ih out size
      | some v =>
        have len : (out ++ [v]).length ≤ 256 := by simp; omega
        simpa only [List.filterMap_cons_some hx, List.append_assoc, List.singleton_append]
          using ih (out ++ [v]) len

private theorem cap (xs ys : List Nat) :
    (xs.take 256 ++ ys).take 256 = (xs ++ ys).take 256 := by
  by_cases h : xs.length ≤ 256
  · rw [List.take_of_length_le h]
  · rw [List.take_append_of_le_length (by rw [List.length_take]; omega),
        List.take_append_of_le_length (by omega), List.take_take, Nat.min_self]

/-- Rejection can span any number of refills. An already complete polynomial
ignores the rest of its block and any later blocks. -/
theorem refills {α : Type} (f : α → Option Nat) (blocks : List (List α)) (out : List Nat)
    (size : out.length ≤ 256) :
    blocks.foldl (fill f) out = (out ++ blocks.flatten.filterMap f).take 256 := by
  induction blocks generalizing out with
  | nil => simp [List.take_of_length_le size]
  | cons xs rest ih =>
    rw [List.foldl_cons, block f out xs size, ih _ (by simp; omega), cap]
    simp

abbrev Triple := UInt8 × UInt8 × UInt8

def uniformWord (t : Triple) : Option Nat :=
  let x := t.1.toNat + 256*t.2.1.toNat + 65536*(t.2.2.toNat &&& 127)
  if x < q then some x else none

def candidate (t : Triple) : Option Nat :=
  let x := (value 8 [t.1.toNat, t.2.1.toNat, t.2.2.toNat]) % 2^23
  if x < q then some x else none

theorem uniform : uniformWord = candidate := by
  funext t
  have h0 := t.1.toBitVec.isLt
  have h1 := t.2.1.toBitVec.isLt
  change t.1.toNat < 256 at h0
  change t.2.1.toNat < 256 at h1
  have mask : t.2.2.toNat &&& 127 = t.2.2.toNat % 128 :=
    Nat.and_two_pow_sub_one_eq_mod _ 7
  have eq : t.1.toNat + 256*t.2.1.toNat + 65536*(t.2.2.toNat &&& 127) =
      value 8 [t.1.toNat, t.2.1.toNat, t.2.2.toNat] % 2^23 := by
    rw [mask]
    simp only [value]
    omega
  simp only [uniformWord, candidate, eq]

theorem nonce (n : UInt16) :
    value 8 [n.toNat % 256, n.toNat / 256] = n.toNat := by
  simp only [value]
  omega

def nibbles (b : UInt8) : List (Fin 16) :=
  [⟨b.toNat % 16, by omega⟩, ⟨b.toNat / 16, by have := b.toBitVec.isLt; change b.toNat < 256 at this; omega⟩]

def etaWord (eta : Nat) (x : Fin 16) : Option Nat :=
  let w := BitVec.ofNat 32 x.val
  let c := if eta = 2 then
    w - (~~~((w - 5).sshiftRight 31) &&& 5) - (~~~((w - 10).sshiftRight 31) &&& 5)
    else w
  if x.val < (if eta = 2 then 15 else 9) then
    some (canonical (BitVec.ofNat 32 eta - c)).toNat else none

def etaSpec (eta : Nat) (x : Fin 16) : Option Nat :=
  if x.val < (if eta = 2 then 15 else 9) then
    some ((q + eta - x.val % (2*eta+1)) % q) else none

theorem eta_stream (eta : Nat) (valid : eta = 2 ∨ eta = 4) (blocks : List (List UInt8)) :
    (blocks.map (·.flatMap nibbles)).foldl (fill (etaWord eta)) [] =
      ((blocks.flatten.flatMap nibbles).filterMap (etaSpec eta)).take 256 := by
  have eq : etaWord eta = etaSpec eta := by
    apply funext
    rcases valid with rfl | rfl <;> decide
  rw [eq, refills _ _ _ (by decide)]
  have h : (blocks.map (·.flatMap nibbles)).flatten = blocks.flatten.flatMap nibbles := by
    induction blocks <;> simp [*]
  rw [h, List.nil_append]

theorem mask_stream (w : Nat) (valid : w = 18 ∨ w = 20) (bytes : List Nat)
    (len : bytes.length = 32*w) :
    let coeff := fun x => (q + 2^(w-1) - x) % q
    bytes.length ≤ 640 ∧
    (unpackLoop w 256 0 0 bytes).map (List.map coeff) =
      some ((digits w 256 (value 8 bytes)).map coeff) := by
  constructor
  · omega
  · rw [unpack_loop _ _ _ _ _ (by decide) (by omega)]
    simp

abbrev Poly := Nat → Nat

def write (a : Poly) (i j s : Nat) : Poly :=
  let moved := fun k => if k = i then a j else a k
  fun k => if k = j then (if s % 2 = 0 then 1 else q-1) else moved k

/-- One byte per attempt. Rejections consume neither a sign nor a position. -/
def draw (i left signs : Nat) (a : Poly) : List UInt8 → Option Poly
  | [] => if left = 0 then some a else none
  | b :: bs =>
    if left = 0 then some a else
    if b.toNat > i then draw i left signs a bs else
    draw (i+1) (left-1) (signs/2) (write a i b.toNat signs) bs

/-- Select the first admissible byte for each sign bit. -/
def challenge (i : Nat) (a : Poly) (bytes : List UInt8) : List Nat → Option Poly
  | [] => some a
  | s :: ss => match bytes.dropWhile (fun b => b.toNat > i) with
    | [] => none
    | b :: bs =>
      let next := fun k => if k = b.toNat then (if s = 0 then 1 else q-1)
                           else if k = i then a b.toNat else a k
      challenge (i+1) next bs ss

theorem challenge_stream (i left signs : Nat) (a : Poly) (bytes : List UInt8) :
    draw i left signs a bytes = challenge i a bytes (digits 1 left signs) := by
  induction bytes generalizing i left signs a with
  | nil => cases left <;> simp [draw, challenge, digits]
  | cons b bs ih =>
    cases left with
    | zero => simp [draw, challenge, digits]
    | succ n =>
      by_cases h : b.toNat > i
      · rw [draw, ite_eq_right (by omega), ite_eq_left h, ih]
        simp [digits, challenge, h]
      · rw [draw, ite_eq_right (by omega), ite_eq_right h, ih]
        simp [digits, challenge, h, write]

abbrev Batch (w : Nat) := Fin w → List Triple
abbrev Counts (w : Nat) := Fin w → List Nat

def advance {w : Nat} (active : Nat) (out : Counts w) (blocks : Batch w) : Counts w :=
  fun lane => if lane.val < active then fill uniformWord (out lane) (blocks lane) else out lane

private theorem projection {w : Nat} (active : Nat) (rounds : List (Batch w))
    (init : Counts w) (lane : Fin w) :
    rounds.foldl (advance active) init lane =
      if lane.val < active then (rounds.map (· lane)).foldl (fill uniformWord) (init lane)
      else init lane := by
  induction rounds generalizing init with
  | nil => simp
  | cons r rs ih =>
    rw [List.foldl_cons, ih]
    by_cases h : lane.val < active <;> simp [advance, h]

/-- After any number of permutations each active destination contains the
corresponding scalar prefix, regardless of other lanes' rejection counts.
No write is performed on the unused lanes of the last group. -/
theorem matrix (w total start : Nat) (rounds : List (Batch w)) (lane : Fin w) :
    rounds.foldl (advance (min w (total-start))) (fun _ => []) lane =
    if start + lane.val < total then
      ((rounds.map (· lane)).flatten.filterMap candidate).take 256 else [] := by
  rw [projection, refills _ _ _ (by decide), uniform, List.nil_append]
  have := lane.isLt
  split <;> split <;> first | rfl | omega

/-- Row-major addressing is a bijection on the active destinations. The
first eight bytes after rho hold column, row, suffix and five zero bytes. -/
theorem address (row col ell : Nat) (hc : col < ell) :
    let index := row*ell + col
    index / ell = row ∧ index % ell = col ∧
      value 8 [index % ell, index / ell, 31, 0, 0, 0, 0, 0] =
        value 8 [col, row] + 31 * 65536 := by
  have he := (Nat.div_mod_unique (show 0 < ell by omega)).2
    (show col + ell * row = row*ell + col ∧ col < ell from
      ⟨by rw [Nat.mul_comm, Nat.add_comm], hc⟩)
  dsimp only
  refine ⟨he.1, he.2, ?_⟩
  rw [he.1, he.2]
  simp [value, Nat.mul_add, Nat.add_assoc]

/-- The first eight little-endian bytes contain all signs. The following
position bytes may include arbitrarily many repeated rejections. -/
theorem challenge_bytes (tau : Nat) (ht : tau ≤ 64) (signs rest : List UInt8)
    (size : signs.length = 8) :
    let word := value 8 (signs.map UInt8.toNat)
    word < 2^64 ∧ (digits 1 tau word).length ≤ 64 ∧
    draw (256-tau) tau word (fun _ => 0) rest =
      challenge (256-tau) (fun _ => 0) rest (digits 1 tau word) := by
  have fit : ∀ x ∈ signs.map UInt8.toNat, x < 2^8 := by
    intro x hx
    obtain ⟨b, _, rfl⟩ := List.mem_map.mp hx
    exact b.toBitVec.isLt
  have bound := value_lt 8 _ fit
  rw [List.length_map, size] at bound
  exact ⟨bound, by rw [digits_length]; exact ht, challenge_stream ..⟩

def Layout (p : MlParams) : Prop :=
  (p.eta = 2 ∨ p.eta = 4) ∧ (p.gammaBits + 1 = 18 ∨ p.gammaBits + 1 = 20) ∧
  p.tau ≤ 64 ∧ p.k ≤ 256 ∧ p.ell ≤ 256 ∧
  ∀ width : Fin 5, width.val = 2 ∨ width.val = 4 →
    ∀ i : Fin 30, i.val < p.k*p.ell →
      let start := i.val / width.val * width.val
      let lane := i.val % width.val
      start + lane = i.val ∧ lane < min width.val (p.k*p.ell-start)

def Samples (p : MlParams) : Prop := ∀ (blocks : List (List UInt8))
    (bytes : List Nat), bytes.length = 32*(p.gammaBits+1) →
    (blocks.map (·.flatMap nibbles)).foldl (fill (etaWord p.eta)) [] =
      ((blocks.flatten.flatMap nibbles).filterMap (etaSpec p.eta)).take 256 ∧
    (unpackLoop (p.gammaBits+1) 256 0 0 bytes).map
      (List.map fun x => (q + 2^p.gammaBits - x) % q) =
      some ((digits (p.gammaBits+1) 256 (value 8 bytes)).map
        fun x => (q + 2^p.gammaBits - x) % q)

private theorem sampled (p : MlParams) (layout : Layout p) : Layout p ∧ Samples p :=
  ⟨layout, fun _ _ len => ⟨eta_stream _ layout.1 _, (mask_stream _ layout.2.1 _ len).2⟩⟩

theorem sampling44 : Layout RustMl.MlDsa44 ∧ Samples RustMl.MlDsa44 :=
  sampled _ (by unfold Layout; decide)
theorem sampling65 : Layout RustMl.MlDsa65 ∧ Samples RustMl.MlDsa65 :=
  sampled _ (by unfold Layout; decide)

private def hit (a : Poly) (k : Fin 256) := a k.val != 0
private def weight (a : Poly) := (List.finRange 256).countP (hit a)

/-- Moving a selected value before overwriting its old position increases
    the number of nonzero positions by at most one, even on a collision. -/
private theorem write_weight (a : Poly) (i j : Fin 256) (s : Nat) :
    weight (write a i.val j.val s) ≤ weight a + 1 := by
  let b := write a i.val j.val s
  have same (l : List (Fin 256)) (hi : i ∉ l) (hj : j ∉ l) :
      l.countP (hit b) = l.countP (hit a) := by
    rw [List.countP_eq_length_filter,List.countP_eq_length_filter]
    apply congrArg List.length
    apply List.filter_congr
    intro k hk
    have ni : k.val ≠ i.val := fun h => hi (Fin.ext h ▸ hk)
    have nj : k.val ≠ j.val := fun h => hj (Fin.ext h ▸ hk)
    simp only [hit,b,write,ite_eq_right nj,ite_eq_right ni]
  have p := List.perm_cons_erase (List.mem_finRange j)
  have nd := List.nodup_finRange 256
  unfold weight
  rw [p.countP_eq (hit b), p.countP_eq (hit a),List.countP_cons,List.countP_cons]
  by_cases h : i = j
  · rw [same _ (h ▸ nd.not_mem_erase) nd.not_mem_erase]
    split <;> omega
  have ii := nd.mem_erase_iff.mpr ⟨h,List.mem_finRange i⟩
  have perm := List.perm_cons_erase ii
  have eq : hit b i = hit a j := by
    have ne : i.val ≠ j.val := fun e => h (Fin.ext e)
    simp [hit,b,write,ne]
  rw [perm.countP_eq (hit b),perm.countP_eq (hit a),List.countP_cons,List.countP_cons,
    same _ (nd.erase j).not_mem_erase (fun ht => nd.not_mem_erase (List.mem_of_mem_erase ht)),eq]
  have : (if hit b j then 1 else 0) ≤ 1 := by split <;> decide
  omega

private def ternary (a : Poly) := ∀ k, a k = 0 ∨ a k = 1 ∨ a k = q-1

private theorem draw_bounds (bytes : List UInt8) (i left signs : Nat) (a result : Poly)
    (fits : i + left ≤ 256) (small : ternary a)
    (ok : draw i left signs a bytes = some result) :
    weight result ≤ weight a + left ∧ ternary result := by
  induction bytes generalizing i left signs a with
  | nil =>
    rw [draw] at ok
    split at ok
    · cases ok; exact ⟨by omega,small⟩
    · cases ok
  | cons b bs ih =>
    rw [draw] at ok
    split at ok
    · cases ok; exact ⟨by omega,small⟩
    split at ok
    · exact ih i left signs a fits small ok
    have next : ternary (write a i b.toNat signs) := by
      intro k
      unfold write
      split
      · split <;> simp
      · dsimp only
        split <;> exact small _
    obtain ⟨count,all⟩ := ih _ _ _ _ (by omega) next ok
    have step := write_weight a ⟨i,by omega⟩ ⟨b.toNat,b.toBitVec.isLt⟩ signs
    dsimp only at step
    exact ⟨by omega,all⟩

theorem draw_canonical (bytes : List UInt8) (tau signs : Nat) (a : Poly) (fits : tau ≤ 64)
    (ok : draw (256-tau) tau signs (fun _ => 0) bytes = some a) (k : Nat) : a k < q := by
  have bound := (draw_bounds bytes _ _ _ _ _ (by omega) (fun _ => Or.inl rfl) ok).2 k
  unfold q at *
  omega

/-- Finite successful prefixes of the eta and challenge streams. -/
structure Streams {p : MlParams} (s : MlComposition.Source p) : Prop where
  eta : ∀ seed nonce, ∃ blocks : List (List UInt8),
    (blocks.map (·.flatMap nibbles)).foldl (fill (etaWord p.eta)) [] =
      List.ofFn (fun k => (s.eta seed nonce p.eta k).val)
  challenge : ∀ bs, ∃ signs rest a,
    draw (256-p.tau) p.tau signs (fun _ => 0) rest = some a ∧
      ∀ k, (s.challenge bs p.tau k).val = a k.val

theorem sampler_bounds {p : MlParams} (profile : MlVerdict.Profile p)
    (s : MlComposition.Source p) (streams : Streams s) : MlComposition.SamplerBounds s := by
  have layout : Layout p := by
    rcases profile with rfl|rfl
    · exact sampling44.1
    · exact sampling65.1
  have draws (bs : LeanCrypto.Bytes) :
      ((List.finRange 256).filter fun k => s.challenge bs p.tau k != 0).length ≤ p.tau ∧
      ∀ k, MlVerdict.Small (s.challenge bs p.tau k) 1 := by
    obtain ⟨signs,rest,a,ok,eq⟩ := streams.challenge bs
    have ht := layout.2.2.1
    obtain ⟨bound,small⟩ := draw_bounds rest (256-p.tau) p.tau signs (fun _ => 0) a (by omega)
      (fun _ => Or.inl rfl) ok
    have empty : weight (fun _ => 0) = 0 := by simp [weight,hit]
    rw [empty,Nat.zero_add,weight,List.countP_eq_length_filter] at bound
    constructor
    · have same : (fun k => s.challenge bs p.tau k != 0) = hit a := by
        funext k
        apply Bool.eq_iff_iff.mpr
        simp [hit, bne_iff_ne, Fin.ext_iff, eq]
      rw [same]
      exact bound
    · intro k
      have h := small k.val
      unfold q at h
      rw [MlVerdict.Small,eq]
      omega
  refine ⟨?_, fun bs => (draws bs).1, fun bs => (draws bs).2⟩
  intro seed nonce k
  obtain ⟨blocks,h⟩ := streams.eta seed nonce
  rw [eta_stream _ layout.1] at h
  have mem : (s.eta seed nonce p.eta k).val ∈
      List.ofFn (fun j => (s.eta seed nonce p.eta j).val) := List.mem_ofFn.mpr ⟨k,rfl⟩
  rw [← h] at mem
  obtain ⟨x,_,hx⟩ := List.mem_filterMap.mp (List.mem_of_mem_take mem)
  have bounded : ∀ n : Fin 16, (etaSpec p.eta n).getD 0 ≤ p.eta ∨
      q ≤ (etaSpec p.eta n).getD 0 + p.eta := by
    rcases layout.1 with e|e <;> rw [e] <;> decide
  specialize bounded x
  rw [hx] at bounded
  exact bounded

theorem sampled_roundtrip {p : MlParams} (profile : MlVerdict.Profile p) :
    MlComposition.PublicRoundtrip p Streams := by
  obtain ⟨q,h⟩ := MlComposition.public_roundtrip profile
  exact ⟨q,fun t s ok => h t s (sampler_bounds profile s ok)⟩

end Dsa.Native.MlSampling

module

public import FastKeccak.Access
public import FastKeccak.Dispatch

@[expose] public section
namespace V160.Production
open EthLib.Base EthLib.Cryptography.Hash Batching.Bytes
open FastKeccak

/-- The scalar path also covers targets without the x86 SSE2 module. The
    four-slot helper can dispatch at runtime or call portable groups. -/
inductive Kernel
  | scalar
  | portable (avx2 : Bool)
  | fast (target : Features) (probe : Bool)

def Kernel.nodes : Kernel → Nat
  | .scalar => 1
  | .portable avx2 => width avx2
  | .fast _ _ => 4

def Kernel.messages : Kernel → Nat
  | .scalar => 1
  | .portable avx2 => width avx2
  | .fast target _ => width target.avx2

theorem widths (target : Features) (probe : Bool) :
    let k := Kernel.fast target probe
    k.nodes = helperWidth target 20 ∧ k.messages = (if target.avx2 then 4 else 2) ∧
      k.nodes / k.messages * k.messages = k.nodes := by
  obtain ⟨layout, outer, groups, _⟩ := fallback_layout target
  rw [outer] at layout groups
  exact ⟨layout.symm, rfl, groups⟩

def bytes (x : List UInt8) : ByteArray := ⟨x.toArray⟩

theorem bytes_size (x : List UInt8) : (bytes x).size = x.length := by
  change x.toArray.size = _
  simp

def nodes : (k : Kernel) → (Fin k.nodes → List UInt8) → Fin k.nodes → List UInt8
  | .scalar, f, i => (Keccak.keccak256 (bytes (f i))).toList.take 20
  | .portable _, f, i => (portable (bytes ∘ f) i).toList.take 20
  | .fast t probe, f, i =>
    (dispatch false t.avx2 t.native (t.get probe) (bytes ∘ f) i).toList.take 20

theorem node_lane (k : Kernel) (f : Fin k.nodes → List UInt8) (i : Fin k.nodes)
    (h : (f i).length < 136) :
    nodes k f i = (Keccak.keccak256 (bytes (f i))).toList.take 20 := by
  have size : (bytes (f i)).size < Rust.rate := by simpa [bytes_size, Rust.rate] using h
  cases k with
  | scalar => rfl
  | portable avx =>
    exact congrArg (fun d => d.toList.take 20) (portable_correct (bytes ∘ f) i size)
  | fast t probe => exact node_prefix t.avx2 t.native (t.get probe) (bytes ∘ f) i size

/-- Replacement of only the mutable payload. A parent uses the low position
    bit to select the order of the two children. -/
def frame (address payload : List UInt8) := address.take 42 ++ payload

theorem prefix_preserved (a v : List UInt8) (h : 42 ≤ a.length) :
    (frame a v).take 42 = a.take 42 ∧ (frame a v).drop 42 = v := by
  have n : (a.take 42).length = 42 := by simp [h]
  simp [frame, n]

def parent (address value sibling : List UInt8) (position : Nat) :=
  frame address (if position % 2 ≠ 0 then sibling ++ value else value ++ sibling)

theorem parent_lane (k : Kernel) (a v s : Fin k.nodes → List UInt8)
    (p : Fin k.nodes → Nat) (i : Fin k.nodes)
    (hv : (v i).length = 20) (hs : (s i).length = 20) :
    nodes k (fun j => parent (a j) (v j) (s j) (p j)) i =
      (Keccak.keccak256 (bytes (parent (a i) (v i) (s i) (p i)))).toList.take 20 := by
  apply node_lane
  simp only [parent, frame, List.length_append, List.length_take]
  split <;> simp [hv, hs] <;> omega

/-- MessageBatch::new precomputes the key, frame, message and padding
    with a zero prefix. Only the first three words are ORed with a
    candidate. The third contains four candidate bytes and four key bytes. -/
def template (tail : List UInt8) (i : Nat) : UInt8 :=
  if i < 20 then 0 else (tail.getD (i-20) 0 ^^^ marker 120 1 i) ^^^ marker 135 128 i

def candidateWord (rho tail : List UInt8) (i : Nat) :=
  let base := word (template tail) (8*i)
  if i < 3 then base ||| word (fun j => rho.getD j 0) (8*i) else base

theorem overlay (rho tail : List UInt8) (hr : rho.length = 20) (i : Nat) :
    candidateWord rho tail i =
      word (fun j => (byteAtOrZero (bytes (rho ++ tail)) j ^^^ marker 120 1 j) ^^^
        marker 135 128 j) (8*i) := by
  apply UInt64.toBitVec_inj.mp
  apply BitVec.eq_of_getLsbD_eq
  intro b hb
  have read (xs : List UInt8) (j : Nat) :
      byteAtOrZero (bytes xs) j = xs.getD j 0 := by
    change (if h : j < xs.toArray.size then xs.toArray[j] else 0) = _
    by_cases h : j < xs.length <;> simp [List.getD_eq_getElem?_getD, h]
  unfold candidateWord
  dsimp only
  split
  · rw [UInt64.toBitVec_or, BitVec.getLsbD_or, word_bit _ _ _ hb, word_bit _ _ _ hb,
      word_bit _ _ _ hb, read]
    by_cases pre : 8*i + b/8 < 20
    · simp (disch := omega) [template, pre, marker, List.getD_eq_getElem?_getD,
        List.getElem?_append_left, show 8*i+b/8 ≠ 120 by omega, show 8*i+b/8 ≠ 135 by omega]
    · simp (disch := omega) [template, pre, List.getD_eq_getElem?_getD,
        List.getElem?_append_right, hr]
  · rw [word_bit _ _ _ hb, word_bit _ _ _ hb, read]
    have past : ¬8*i + b/8 < 20 := by omega
    simp (disch := omega) [template, past, List.getD_eq_getElem?_getD,
      List.getElem?_append_right, hr]

def loadedCandidate (rho tail : List UInt8) :=
  mix Keccak.State.zero (candidateWord rho tail)

theorem load_message (rho tail : List UInt8) (hr : rho.length = 20) (ht : tail.length = 100) :
    loadedCandidate rho tail = load (bytes (rho ++ tail)) := by
  let m := bytes (rho ++ tail)
  have size : m.size = 120 := by simp [m, bytes_size, hr, ht]
  have block0 : block Keccak.State.zero (byteAtOrZero m) =
      Keccak.Internal.absorbBlock 136 Keccak.State.zero (Keccak.Internal.laneAt m) 0 := by
    simpa only [Nat.zero_add] using block_eq Keccak.State.zero m 0
  unfold loadedCandidate
  rw [show candidateWord rho tail = _ from funext (overlay rho tail hr)]
  change block Keccak.State.zero _ = load m
  rw [block_marker _ _ _ _ (by decide), block_marker _ _ _ _ (by decide), block0,
      load_eq _ (by rw [size]; decide)]
  simp only [inputState, size, Rust.rate, Rust.suffix, Rust.finalWord]

def digests {w : Nat} (rho : Fin w → List UInt8) (tail : List UInt8) (i : Fin w) :=
  store (Batching.KeccakModel.permute (pack fun j => loadedCandidate (rho j) tail)) i

theorem message_lane {w : Nat} (rho : Fin w → List UInt8) (tail : List UInt8) (i : Fin w)
    (hr : ∀ j, (rho j).length = 20) (ht : tail.length = 100) :
    digests rho tail i = Keccak.keccak256 (bytes (rho i ++ tail)) := by
  let f := fun j => bytes (rho j ++ tail)
  have eq : (fun j => loadedCandidate (rho j) tail) = load ∘ f :=
    funext fun j => load_message _ _ (hr j) ht
  rw [digests, eq]
  exact portable_correct f i (by simp [f, bytes_size, hr, ht, Rust.rate])

/-- Indices submitted to full groups and then to the scalar suffix. The
    statement covers the residual FORS tree and short windows as well. -/
def visits (w : Nat) (tail : Nat) : Nat → Nat → List Nat
  | 0, first => List.range' first tail
  | g+1, first => List.range' first w ++ visits w tail g (first+w)

theorem ordered (w n first : Nat) :
    visits w (n%w) (n/w) first = List.range' first n := by
  have eq (g : Nat) (start : Nat) :
      visits w (n%w) g start = List.range' start (w*g+n%w) := by
    induction g generalizing start with
    | zero => simp [visits]
    | succ g ih =>
      rw [visits, ih, show w*(g+1)+n%w = w+(w*g+n%w) by rw [Nat.mul_succ]; omega, List.range'_append_1]
  rw [eq, Nat.div_add_mod]

theorem partial_batches (k : Kernel) :
    let w := k.nodes
    40 % w = 0 ∧ 17 % w = (if w = 1 then 0 else 1) ∧
      17 / w * w + 17 % w = 17 ∧ 0 < w ∧ 0 < k.messages := by
  cases k with
  | scalar => decide
  | portable avx => cases avx <;> decide
  | fast t probe => rcases t with ⟨a,f,v⟩; cases a <;> cases f <;> cases v <;> cases probe <;> decide

/-- An observation of one permutation inside the signer. Other slots may
    hold arbitrary states. The external path covers scalar calls and XOF. -/
inductive Slot (k : Kernel) where
  | single
  | node (lane : Fin k.nodes)
  | message (lane : Fin k.messages)

def insertAt {n : Nat} (others : Nat → Keccak.State) (i : Fin n) (s : Keccak.State) :=
  fun j => if j = i then s else others j.val

open Batching.KeccakModel in
def nodeStep : (k : Kernel) → (Fin k.nodes → Keccak.State) → Fin k.nodes → Keccak.State
  | .scalar, f, i => Keccak.keccakF (f i)
  | .portable _, f, i => project (Batching.KeccakModel.permute (pack f)) i
  | .fast t probe, f, i =>
    if selected false 20 t.native (t.get probe)
    then project (FastKeccak.run (transpose f) Rust.schedule) i
    else
      let w := width t.avx2
      let group := fun j : Fin w =>
        f ⟨i.val / w * w + j.val, group_bound t.avx2 i j⟩
      project (Batching.KeccakModel.permute (pack group)) ⟨i.val % w, Nat.mod_lt _ (width_pos t.avx2)⟩

theorem node_step (k : Kernel) (f : Fin k.nodes → Keccak.State) (i : Fin k.nodes) :
    nodeStep k f i = Keccak.keccakF (f i) := by
  cases k with
  | scalar => rfl
  | portable avx =>
    change Batching.KeccakModel.project (Batching.KeccakModel.permute (pack f)) i = _
    rw [Batching.KeccakModel.project_permute, pack_project]
  | fast t probe =>
    simp only [nodeStep]
    split
    · exact (FastKeccak.permute (transpose f) i).trans (congrArg Keccak.keccakF (transpose_project f i))
    · rw [Batching.KeccakModel.project_permute, pack_project]
      apply congrArg Keccak.keccakF
      apply congrArg f
      exact Fin.ext (by simp only [Nat.mul_comm _ (width t.avx2), Nat.div_add_mod])

def step {k : Kernel} (slot : Slot k) (others : Nat → Keccak.State) (s : Keccak.State) :=
  match slot with
  | .single => Keccak.keccakF s
  | .node i => nodeStep k (insertAt others i s) i
  | .message i =>
    Batching.KeccakModel.project (Batching.KeccakModel.permute (pack (insertAt others i s))) i

theorem step_eq {k : Kernel} (slot : Slot k) (others : Nat → Keccak.State) (s : Keccak.State) :
    step slot others s = Keccak.keccakF s := by
  cases slot <;> simp [step, node_step, Batching.KeccakModel.project_permute, pack_project, insertAt]

end V160.Production

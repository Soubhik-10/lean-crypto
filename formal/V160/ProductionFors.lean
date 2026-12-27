module
public import V160.ProductionLanes
public import V160.Reader
public import X86Lanes
public import Dsa.Native.SlhTree

@[expose] public section
namespace V160.Production
open SharedShake.Consumers

/-- A batched WOTS+C leaf consumes the same forty secrets in order as
    the scalar reader, including reads that straddle a rate block. -/
theorem wots_groups (k : Kernel) (base : Vector UInt8 29) (key : UInt32)
    (seed : Vector UInt8 32) :
    (visits k.nodes 0 (40/k.nodes) 0).map (takeSecret SharedShake.keccak
      (address base SharedShake.Rust.secretDomains.1 key 0) seed) =
    (List.range 40).map fun i =>
      (Implementation.Shake256.read LeanVM.Semantics.keccakF1600
        ⟨address base 5 key 0 ++ seed.toList, 20*i⟩ 20).1 := by
  have order := ordered k.nodes 40 0
  rw [(partial_batches k).1] at order
  rw [order, List.range_eq_range']
  exact List.map_congr_left fun i _ => Reader.wots base key seed i

namespace Fors
open EthLib.Cryptography.Hash
open Dsa.Native.Slh
open LeanCrypto.Merkle
set_option maxHeartbeats 1000000
attribute [local irreducible] Keccak.keccak256

abbrev Node := Vector UInt8 20
abbrev Slots := Nat → Node

structure Lane where
  stack : Slots
  opening : Slots

def store (xs : Slots) (atSlot : Nat) (v : Node) : Slots :=
  fun i => if i = atSlot then v else xs i

def asNode (xs : List UInt8) : Node := Vector.ofFn fun i => xs.getD i.val 0

theorem node_bytes (xs : List UInt8) (h : xs.length = 20) : (asNode xs).toList = xs := by
  apply List.ext_getElem
  · simp [h]
  intro i _ hi
  simp [asNode, List.getD_eq_getElem?_getD, hi]

def index (tree leaf height : Nat) := (tree * 2^10 + leaf) / 2^height

abbrev Address := Nat → Nat → List UInt8

/-- The opening starts with a secret. Authentication level zero occupies slot one. -/
def view (s : Lane) : Tree.State Node := ⟨s.stack, fun h => s.opening (h+1)⟩

def digest (addr : List UInt8) (payload : List UInt8) :=
  asNode ((Keccak.keccak256 (bytes (frame addr payload))).toList.take 20)

def combine (addr : Address) (height pos : Nat) (pair : Node × Node) :=
  digest (addr height pos) (pair.1.toList ++ pair.2.toList)

def startNode (addr : Address) (secret : Nat → Node) (tree pos : Nat) :=
  digest (addr 0 pos) (secret (pos - tree*1024)).toList

variable (k : Kernel)

/-- sign_batch tests lane zero, writes siblings before overwriting the
    accumulated nodes, and stores the row at the first unmerged height. -/
def batch (zero : Fin k.nodes) (trees targets : Fin k.nodes → Nat) (leaf : Nat)
    (addr : Fin k.nodes → Address) (s : Fin k.nodes → Lane)
    (v : Fin k.nodes → Node) (height : Nat) : Nat → Fin k.nodes → Lane
  | 0 => fun i => {s i with stack := store (s i).stack height (v i)}
  | fuel+1 =>
    let pos := fun i => index (trees i) leaf height
    if pos zero % 2 = 1 then
      let left := fun i => (s i).stack height
      let written := fun i =>
        let wanted := targets i / 2^height
        if pos i / 2 = wanted / 2 then
          let sibling := if wanted % 2 = 0 then v i else left i
          {s i with opening := store (s i).opening (height+1) sibling}
        else s i
      let next := nodes k fun i => parent (addr i (height+1) (pos i / 2))
        (v i).toList (left i).toList (pos i)
      batch zero trees targets leaf addr written (fun i => asNode (next i)) (height+1) fuel
    else fun i => {s i with stack := store (s i).stack height (v i)}

theorem merge (zero : Fin k.nodes) (trees targets : Fin k.nodes → Nat) (leaf : Nat)
    (addr : Fin k.nodes → Address) (s : Fin k.nodes → Lane)
    (v : Fin k.nodes → Node) (height fuel : Nat) (bound : height + fuel ≤ 10)
    (i : Fin k.nodes) :
    let out := batch k zero trees targets leaf addr s v height fuel i
    view out = Tree.push (combine (addr i)) (targets i) true fuel height
      (index (trees i) leaf height) (v i) (view (s i)) ∧
    out.opening 0 = (s i).opening 0 := by
  induction fuel generalizing height s v with
  | zero => exact ⟨rfl, rfl⟩
  | succ fuel ih =>
    have same : index (trees zero) leaf height % 2 = index (trees i) leaf height % 2 := by
      unfold index
      rw [X86.merge_bit _ _ _ (by omega), X86.merge_bit (trees i) _ _ (by omega)]
    rw [batch, Tree.push]
    dsimp only
    rw [same]
    split
    · rename_i odd
      refine ⟨(ih _ _ _ (by omega)).1.trans ?_, (ih _ _ _ (by omega)).2.trans ?_⟩
      · have hash := parent_lane k (fun j => addr j (height+1) (index (trees j) leaf height / 2))
          (fun j => (v j).toList)
          (fun j => ((s j).stack height).toList) (fun j => index (trees j) leaf height)
          i (by simp) (by simp)
        have step : index (trees i) leaf (height+1) = index (trees i) leaf height / 2 := by
          rw [index, index, Nat.pow_succ 2 height, Nat.div_div_eq_div_mul]
        rw [hash, step]
        simp only [parent, odd]
        congr 1
        simp only [Tree.record, view, Nat.pow_succ, ← Nat.div_div_eq_div_mul, true_and]
        split
        · rename_i h
          simp [store, h]
        · rename_i h
          simp [h]
      · split <;> rfl
    · exact ⟨rfl, rfl⟩

def selected (tree target leaf : Nat) (value : Node) (s : Lane) :=
  if tree * 1024 + leaf = target then {s with opening := store s.opening 0 value} else s

def push (zero : Fin k.nodes) (trees targets : Fin k.nodes → Nat)
    (addr : Fin k.nodes → Address) (secret : Fin k.nodes → Nat → Node)
    (s : Fin k.nodes → Lane) (leaf : Nat) :=
  let written := fun i => selected (trees i) (targets i) leaf (secret i leaf) (s i)
  let row := nodes k fun i => frame (addr i 0 (trees i*1024 + leaf)) (secret i leaf).toList
  batch k zero trees targets leaf addr written (fun i => asNode (row i)) 0 10

/-- Project the whole stack and opening, including the selected secret.
    This holds after any prefix and in particular all 1024 leaves. -/
theorem stack (zero : Fin k.nodes) (trees targets : Fin k.nodes → Nat)
    (addr : Fin k.nodes → Address) (secret : Fin k.nodes → Nat → Node)
    (s : Fin k.nodes → Lane) (leaves : List Nat) (i : Fin k.nodes) :
    let out := leaves.foldl (push k zero trees targets addr secret) s i
    let indices := leaves.map (trees i*1024 + ·)
    view out = indices.foldl (fun st pos =>
      Tree.push (combine (addr i)) (targets i) true 10 0 pos
        (startNode (addr i) (secret i) (trees i) pos) st) (view (s i)) ∧
    out.opening 0 = if targets i ∈ indices then secret i (targets i - trees i*1024)
      else (s i).opening 0 := by
  induction leaves generalizing s with
  | nil => simp
  | cons leaf leaves ih =>
    let next := push k zero trees targets addr secret s leaf
    have step := merge k zero trees targets leaf addr
      (fun j => selected (trees j) (targets j) leaf (secret j leaf) (s j))
      (fun j => asNode (nodes k (fun l => frame (addr l 0 (trees l*1024+leaf))
        (secret l leaf).toList) j)) 0 10 (by decide) i
    have state := step.1
    rw [node_lane _ _ i (by simp [frame]; omega)] at state
    simp only [List.foldl_cons, List.map_cons]
    refine ⟨(ih next).1.trans ?_, (ih next).2.trans ?_⟩
    · rw [show view (next i) = _ from state]
      have keep : ∀ t u j v a, view (selected t u j v a) = view a := by
        intros; unfold selected; split <;> simp [view, store]
      rw [keep]
      simp only [startNode, Nat.add_sub_cancel_left, index, Nat.pow_zero, Nat.div_one]
      rfl
    · rw [show (next i).opening 0 = _ from step.2]
      by_cases hit : trees i*1024 + leaf = targets i
      · simp [selected, store, ← hit]
      · simp [selected, hit, Ne.symm hit]

def shared (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32)
    (tree : Fin 17) (leaf : Nat) :=
  let pre := address base SharedShake.Rust.secretDomains.2 key
    (tree.val.toUInt32 <<< SharedShake.Rust.secretShape.1.toUInt32)
  asNode (takeSecret SharedShake.keccak pre seed leaf)

def reference (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32)
    (tree : Fin 17) (leaf : Nat) :=
  let pre := address base 6 key (tree.val*1024).toUInt32
  asNode (Implementation.Shake256.read LeanVM.Semantics.keccakF1600
    ⟨pre ++ seed.toList, 20*leaf⟩ 20).1

/-- The batched stack consumes the shared reader for each tree. The
    independent serial run consumes the scalar translation's reader. -/
theorem tree (zero : Fin k.nodes) (trees : Fin k.nodes → Fin 17)
    (targets : Fin k.nodes → Nat) (addr : Fin k.nodes → Address)
    (base : Vector UInt8 29) (key : UInt32) (seed : Vector UInt8 32)
    (s : Fin k.nodes → Lane) (i : Fin k.nodes) (ht : targets i / 2^10 = (trees i).val) :
    let out := (List.range 1024).foldl (push k zero (fun j => (trees j).val) targets addr
      (fun j => shared base key seed (trees j))) s i
    let keys := reference base key seed (trees i)
    let value := node (startNode (addr i) keys (trees i).val) Prod.mk (combine (addr i))
    out.stack 10 = value 10 (trees i).val ∧
    out.opening 0 = keys (targets i - (trees i).val*1024) ∧
    ∀ h < 10, out.opening (h+1) = value h (siblingIndex (targets i) h) := by
  have same : shared base key seed (trees i) = reference base key seed (trees i) := by
    funext leaf
    exact congrArg asNode (Reader.fors base key seed trees (fun _ => leaf) i).1
  have step := stack k zero (fun j => (trees j).val) targets addr
    (fun j => shared base key seed (trees j)) s (List.range 1024) i
  dsimp only at step ⊢
  rw [← List.range'_eq_map_range, same] at step
  have hit := (Tree.visits_target (targets i) 10).1
  rw [ht] at hit
  rw [ite_eq_left hit] at step
  have res := Tree.build (startNode (addr i) (reference base key seed (trees i)) (trees i).val)
    (combine (addr i)) (targets i) true 10 (view (s i))
  dsimp only [Tree.sweep] at res
  rw [ht, ← step.1] at res
  simp only [view] at res
  exact ⟨res.1, step.2, res.2⟩

def treeAddress (base : Vector UInt8 29) (key : UInt32) : Address :=
  fun height pos => base.toList ++ [3] ++ be32 key ++ be32 height.toUInt32 ++ be32 pos.toUInt32

theorem hash_bytes (base : Vector UInt8 29) (key : UInt32) (height pos : Nat)
    (payload : List UInt8) :
    let addr := treeAddress base key height pos
    addr.length = 42 ∧ (digest addr payload).toList =
      (Keccak.keccak256 (bytes (addr ++ payload))).toList.take 20 := by
  have len : (treeAddress base key height pos).length = 42 := by simp [treeAddress, be32]
  refine ⟨len, ?_⟩
  rw [digest, frame, List.take_of_length_le (Nat.le_of_eq len), node_bytes]
  rw [List.length_take, Vector.length_toList]
  rfl

/-- The opening produced by the batched path reconstructs its own root
    under the same addressed hashes as the serial Merkle traversal. -/
theorem opening (zero : Fin k.nodes) (trees : Fin k.nodes → Fin 17)
    (chosen : Fin k.nodes → Fin 1024) (base : Vector UInt8 29) (key : UInt32)
    (seed : Vector UInt8 32) (s : Fin k.nodes → Lane) (i : Fin k.nodes) :
    let targets := fun j => (trees j).val * 1024 + (chosen j).val
    let addr := treeAddress base key
    let out := (List.range 1024).foldl (push k zero (fun j => (trees j).val) targets
      (fun _ => addr) (fun j => shared base key seed (trees j))) s i
    let pre := address base 6 key ((trees i).val*1024).toUInt32
    (out.opening 0).toList = (Implementation.Shake256.read LeanVM.Semantics.keccakF1600
      ⟨pre ++ seed.toList, 20*(chosen i).val⟩ 20).1 ∧
    climb Prod.mk (combine addr) (digest (addr 0 (targets i)) (out.opening 0).toList)
      (targets i) ((List.range 10).map fun h => out.opening (h+1)) = out.stack 10 := by
  let targets := fun j => (trees j).val * 1024 + (chosen j).val
  let addr := treeAddress base key
  have target : targets i / 2^10 = (trees i).val := by dsimp [targets]; omega
  obtain ⟨root, selectedKey, path⟩ := tree k zero trees targets (fun _ => addr) base key seed s i target
  dsimp only at root selectedKey path ⊢
  rw [selectedKey]
  constructor
  · rw [show targets i - (trees i).val*1024 = (chosen i).val by simp [targets], reference,
      node_bytes _ (Implementation.Shake256.read_length _ _ _)]
  · have auth := List.map_congr_left (l := List.range 10) fun h hh =>
      path h (List.mem_range.mp hh)
    rw [root, auth]
    have proof := climb_path (startNode addr (reference base key seed (trees i)) (trees i).val)
      Prod.mk (combine addr) (targets i) 10
    rw [target] at proof
    exact proof

end Fors
end V160.Production

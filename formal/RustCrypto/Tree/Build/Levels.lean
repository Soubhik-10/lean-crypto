module
public import Statement.LeanSphincs
@[expose] public section
namespace RustCrypto.BuildRoot
open Sphincs

def merkleNode (leaf : Nat → Bytes) (parent : Nat → Nat → Bytes → Bytes) : Nat → Nat → Bytes
  | 0, i => leaf i
  | h+1, i => parent (h+1) i (merkleNode leaf parent h (2*i) ++ merkleNode leaf parent h (2*i+1))

theorem mapM_id {α β : Type} (xs : List α) (f : α → β) : xs.mapM (m := Id) f = xs.map f :=
  List.idRun_mapM

private theorem row_at (size : Nat) (f : Nat → Bytes) (i : Nat) (hi : i < size) :
    ((List.range size).map f).getD i [] = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The release's breadth-first rows contain the native recursively evaluated nodes. -/
theorem merkle_levels (leaf : Nat → Bytes) (parent : Nat → Nat → Bytes → Bytes) (height : Nat) :
    ∀ k, k ≤ height → merkleLevels (m := Id) parent k ((List.range (2^height)).map leaf) =
      (List.range (k+1)).map (fun z => (List.range (2^(height-z))).map (merkleNode leaf parent z))
  | 0, _ => by simp [merkleLevels, merkleNode, Pure.pure]
  | k+1, hk => by
    have hp : 2^(height-k) = 2*2^(height-(k+1)) := by
      rw [show height-k = (height-(k+1))+1 by omega, Nat.pow_succ, Nat.mul_comm]
    rw [merkleLevels]
    simp only [Bind.bind, Pure.pure, mapM_id]
    rw [merkle_levels leaf parent height k (by omega), List.range_succ (n := k+1), List.map_append,
      List.range_succ (n := k), List.map_append, List.map_singleton, List.getLastD_concat]
    congr 1
    rw [List.map_singleton, List.length_map, List.length_range, hp, Nat.mul_div_cancel_left _ (by decide)]
    congr 1
    apply List.map_congr_left
    intro i hi
    have hib := List.mem_range.mp hi
    rw [row_at _ _ _ (by omega),row_at _ _ _ (by omega)]
    rfl

theorem level_at (leaf : Nat → Bytes) (parent : Nat → Nat → Bytes → Bytes)
    (height level index : Nat) (hl : level ≤ height) (hi : index < 2^(height-level)) :
    ((merkleLevels (m := Id) parent height ((List.range (2^height)).map leaf)).getD level []).getD index [] =
      merkleNode leaf parent level index := by
  rw [merkle_levels leaf parent height height (by omega)]
  simp [List.getD_eq_getElem?_getD, show level < height+1 by omega, hi]

def levelNode (levels : List (List Sphincs.Bytes)) (height index : Nat) : Sphincs.Bytes :=
  (levels.getD height []).getD index []

def treeLevels (key : Sphincs.SigningKey) (layer tree height : Nat) : List (List Sphincs.Bytes) :=
  Sphincs.merkleLevels (m := Id) (Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree)
    height ((List.range (2^height)).map (Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600
      key.publicSeed key.seed layer tree))

theorem tree_levels_at (key : Sphincs.SigningKey) (layer tree height level index : Nat)
    (hl : level ≤ height) (hi : index < 2^(height-level)) :
    levelNode (treeLevels key layer tree height) level index = merkleNode
      (Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed layer tree)
      (Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree) level index :=
  level_at _ _ height level index hl hi

theorem tree_levels_root (key : Sphincs.SigningKey) (layer tree height : Nat) :
    levelNode (treeLevels key layer tree height) height 0 = merkleNode
      (Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed layer tree)
      (Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree) height 0 :=
  tree_levels_at key layer tree height height 0 (Nat.le_refl _) (Nat.two_pow_pos _)

end RustCrypto.BuildRoot

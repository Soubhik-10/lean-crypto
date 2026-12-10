module
public import RustCrypto.Tree.Build.Root
@[expose] public section
namespace RustCrypto.BuildRoot
open Sphincs
open Sphincs.KeyGenerationAndSigning

def merkleNode (leaf : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest) : Nat → Nat → Digest
  | 0, i => leaf i
  | h+1, i => parent (h+1) i (nodePayload (merkleNode leaf parent h (2*i)) (merkleNode leaf parent h (2*i+1)))

private theorem mapM_id {α β} (xs : List α) (f : α → β) : xs.mapM (m := Id) f = xs.map f :=
  List.idRun_mapM

private theorem row_at (size : Nat) (f : Nat → Digest) (i : Nat) (hi : i < size) :
    ((List.range size).map f).getD i 0 = f i := by
  simp [List.getD_eq_getElem?_getD, hi]

/-- The pinned breadth-first Merkle construction yields the same root as the
left/right recurrence used by the translated Rust traversal. -/
theorem level_root (leaf : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest)
    (remaining base : Nat) :
    let row := (List.range (2^remaining)).map (merkleNode leaf parent base)
    levelNode (merkleLevelsFrom (m := Id) parent base row remaining) remaining 0 =
      merkleNode leaf parent (base+remaining) 0 := by
  induction remaining generalizing base with
  | zero => simp [merkleLevelsFrom, levelNode, Pure.pure]
  | succ n ih =>
    let row := (List.range (2^(n+1))).map (merkleNode leaf parent base)
    have hlen : row.length / 2 = 2^n := by simp [row, Nat.pow_succ]
    have habove : (List.range (row.length / 2)).map (fun i => parent (base+1) i
          (nodePayload (row.getD (2*i) 0) (row.getD (2*i+1) 0))) =
        (List.range (2^n)).map (merkleNode leaf parent (base+1)) := by
      rw [hlen]
      apply List.map_congr_left
      intro i hi
      have hib := List.mem_range.mp hi
      dsimp only [row]
      rw [row_at (2^(n+1)) _ (2*i) (by rw [Nat.pow_succ]; omega),
          row_at (2^(n+1)) _ (2*i+1) (by rw [Nat.pow_succ]; omega)]
      rfl
    change levelNode (merkleLevelsFrom (m := Id) parent base row (n+1)) (n+1) 0 = _
    simp only [merkleLevelsFrom, Bind.bind, Pure.pure, mapM_id, habove, levelNode, List.getD_cons_succ]
    simpa only [levelNode, Nat.add_assoc, Nat.add_comm 1 n] using ih (base+1)

/-- The statement's XMSS root is the recursive hash of its WOTS public leaves. -/
theorem tree_levels_root (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) :
    levelNode (treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key layer tree) (layerHeight layer) 0 =
      merkleNode (fun i => otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (leafOfNat i))
        (fun h i => Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
        (layerHeight layer) 0 := by
  unfold treeLevels
  simp only [Bind.bind, mapM_id, merkleLevels]
  simpa only [merkleNode, Nat.zero_add] using level_root
    (fun i => otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree (leafOfNat i))
    (fun h i => Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.node layer tree h i))
    (layerHeight layer) 0

end RustCrypto.BuildRoot

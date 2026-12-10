module
public import RustCrypto.Fors.Batch.Leaf
public import RustCrypto.Tree.ClimbBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.Climb RustCrypto.ClimbBridge

private def positionAt (tree : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex) (level : Nat) :=
  tree.val * 2^(10-level) + leaf.val / 2^level

private theorem position_halves (tree : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex)
    (level : Nat) (hl : level < 10) :
    positionAt tree leaf level / 2 = positionAt tree leaf (level+1) ∧
      positionAt tree leaf level % 2 = leaf.val / 2^level % 2 := by
  have he : 10-level = (10-(level+1))+1 := by omega
  have hp : tree.val * 2^(10-level) = 2*(tree.val * 2^(10-(level+1))) := by
    rw [he, Nat.pow_succ]
    ring
  unfold positionAt
  rw [hp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

private def foldAt (seed : Node) (idx : Sphincs.Index) (tree : Sphincs.ForsTreeIndex)
    (leaf : Sphincs.ForsLeafIndex) (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) : Sphincs.Digest :=
  Sphincs.foldPath (m := Id)
    (fun l n => Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
      (nativeNode seed) (.forsNode idx tree (l+1) n)) leaf.val
    (fun l => if h : l < Sphincs.forsTreeHeight then (nativeOpening opening).path ⟨l,h⟩ else 0) level
    (Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600
      (nativeNode seed) idx tree leaf (nativeOpening opening).secret)

private theorem walk_native (opening : Aeneas.Std.Array U8 198#usize) (seed : Node)
    (idx : Sphincs.Index) (tree : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex)
    (fuel level : Nat) (position : U32) (node : Node) (address : Address)
    (hbound : level + fuel = 10) (hpos : position.val = positionAt tree leaf level)
    (hnode : nativeNode node = foldAt seed idx tree leaf opening level) (hf : forsFrame address seed idx) :
    nativeNode (walk opening fuel level position node address).1 = foldAt seed idx tree leaf opening 10 ∧
      forsFrame (walk opening fuel level position node address).2 seed idx := by
  induction fuel generalizing level position node address with
  | zero => simp only [Nat.add_zero] at hbound; subst level; exact ⟨hnode,hf⟩
  | succ fuel ih =>
    have hl : level < 10 := by omega
    have hl' : level < Sphincs.forsTreeHeight := hl
    let height := stepWord (level+1)
    let parent := halfPosition position
    let current := positioned address height parent
    let sibling := readNode opening (level+1)
    let next := parentStep current position node sibling
    have hheight : height.val = level+1 := step_word_value _ (by omega)
    have hpar : parent.val = positionAt tree leaf (level+1) := by
      rw [half_position_val, hpos, (position_halves tree leaf level hl).1]
    have hright : ((position &&& 1#u32) != 0#u32) = leaf.val.testBit level := by
      rw [right_position, hpos, (position_halves tree leaf level hl).2, Nat.testBit_eq_decide_div_mod_eq]
      by_cases hz : leaf.val / 2^level % 2 = 0
      · simp [hz]
      · simp [show leaf.val / 2^level % 2 = 1 by omega]
    have hprefix := positioned_prefix address seed idx height parent hf
    rw [hheight, hpar] at hprefix
    have hs := parent_step_native current node sibling position (nativeNode seed)
      (Sphincs.forsNodeAddress idx tree (level+1) (leaf.val/2^(level+1))) hprefix
    have hn : nativeNode next.1 = foldAt seed idx tree leaf opening (level+1) := by
      rw [show nativeNode next.1 = _ from hs.1, hright, hnode]
      unfold foldAt
      simp only [Sphincs.foldPath, dite_eq_left hl']
      rfl
    have hnframe : forsFrame next.2 seed idx := by
      have hn40 := congrArg (List.take 32) hs.2
      simp only [List.take_take] at hn40
      exact hn40.trans (positioned_frame address seed idx height parent hf)
    exact ih (level+1) parent next.1 next.2 (by omega) hpar hn hnframe

theorem recover_tree_native (address : Address) (opening : Aeneas.Std.Array U8 198#usize)
    (position : U32) (seed : Node) (idx : Sphincs.Index)
    (tree : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex)
    (hpos : position.val = tree.val*1024 + leaf.val) (hf : forsFrame address seed idx) :
    let first := leafStep address opening position
    let out := walk opening 10 0 position first.1 first.2
    nativeNode out.1 = Sphincs.Verification.forsTreeRecover (m := Id) LeanVM.Semantics.keccakF1600
      (nativeNode seed) idx tree leaf (nativeOpening opening) ∧ forsFrame out.2 seed idx := by
  have h := leaf_step_native address opening position seed idx tree leaf hpos hf
  exact walk_native opening seed idx tree leaf 10 0 position _ _ rfl (by simpa [positionAt] using hpos) h.1 h.2

end RustCrypto.ForsBatch

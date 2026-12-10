module
public import RustCrypto.Fors.Batch.Leaf
public import RustCrypto.Tree.ClimbBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.Climb RustCrypto.ClimbBridge

private def positionAt (tree leaf : Nat) (level : Nat) :=
  tree * 2^(10-level) + leaf / 2^level

private theorem position_halves (tree leaf : Nat)
    (level : Nat) (hl : level < 10) :
    positionAt tree leaf level / 2 = positionAt tree leaf (level+1) ∧
      positionAt tree leaf level % 2 = leaf / 2^level % 2 := by
  have he : 10-level = (10-(level+1))+1 := by omega
  have hp : tree * 2^(10-level) = 2*(tree * 2^(10-(level+1))) := by
    rw [he, Nat.pow_succ]
    ring
  unfold positionAt
  rw [hp, Nat.pow_succ, ← Nat.div_div_eq_div_mul]
  omega

/-- The computation for one opening in the release's FORS verifier. -/
def recoverOpening (seed : Sphincs.Bytes) (idx tree leaf : Nat) (opening : Sphincs.Bytes) : Sphincs.Bytes :=
  let node := Sphincs.forsNode (m := Id) LeanVM.Semantics.keccakF1600 seed
    (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 tree
  Sphincs.climb node (node 0 leaf (opening.take 18)) leaf (Sphincs.chunks (opening.drop 18) 18)

private def foldFrom (opening : Aeneas.Std.Array U8 198#usize) (seed : Node)
    (idx tree leaf level fuel : Nat) (value : Sphincs.Bytes) : Sphincs.Bytes :=
  let node := Sphincs.forsNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
    (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 tree
  foldLevels node (fun z => nativeNode (readNode opening (z+1))) leaf level fuel value

private theorem walk_native (opening : Aeneas.Std.Array U8 198#usize) (seed : Node)
    (idx tree leaf fuel level : Nat) (position : U32) (node : Node) (address : Address)
    (hbound : level + fuel = 10) (hpos : position.val = positionAt tree leaf level)
    (hf : forsFrame address seed idx) :
    nativeNode (walk opening fuel level position node address).1 =
      foldFrom opening seed idx tree leaf level fuel (nativeNode node) ∧
      forsFrame (walk opening fuel level position node address).2 seed idx := by
  induction fuel generalizing level position node address with
  | zero => exact ⟨rfl, hf⟩
  | succ fuel ih =>
    have hl : level < 10 := by omega
    let height := stepWord (level+1)
    let parent := halfPosition position
    let current := positioned address height parent
    let sibling := readNode opening (level+1)
    let next := parentStep current position node sibling
    have hheight : height.val = level+1 := step_word_value _ (by omega)
    have hpar : parent.val = positionAt tree leaf (level+1) := by
      rw [half_position_val, hpos, (position_halves tree leaf level hl).1]
    have hright : ((position &&& 1#u32) != 0#u32) = decide (leaf / 2^level % 2 ≠ 0) := by
      rw [right_position, hpos, (position_halves tree leaf level hl).2]
    have hprefix := positioned_prefix address seed idx height parent hf
    rw [hheight, hpar] at hprefix
    have hs := parent_step_native current node sibling position (nativeNode seed) _ hprefix
    have hnframe : forsFrame next.2 seed idx := by
      have hn40 := congrArg (List.take 32) hs.2
      simp only [List.take_take] at hn40
      exact hn40.trans (positioned_frame address seed idx height parent hf)
    have hr := ih (level+1) parent next.1 next.2 (by omega) hpar hnframe
    refine ⟨hr.1.trans ?_, hr.2⟩
    rw [show nativeNode next.1 = _ from hs.1, hright]
    simp only [foldFrom, foldLevels, List.range'_succ, List.map_cons, List.zipIdx_cons, List.foldlM_cons]
    by_cases hz : leaf / 2^level % 2 = 0 <;> simp only [hz, ne_eq, not_true_eq_false,
      decide_false, Bool.false_eq_true, ite_false, ite_true, not_false_eq_true, decide_true] <;> rfl

theorem recover_tree_native (address : Address) (opening : Aeneas.Std.Array U8 198#usize)
    (position : U32) (seed : Node) (idx tree leaf : Nat)
    (hpos : position.val = tree*1024 + leaf) (hf : forsFrame address seed idx) :
    let first := leafStep address opening position
    let out := walk opening 10 0 position first.1 first.2
    nativeNode out.1 = recoverOpening (nativeNode seed) idx tree leaf (AddressBridge.native opening).toList ∧
      forsFrame out.2 seed idx := by
  have h := leaf_step_native address opening position seed idx tree leaf hpos hf
  have hw := walk_native opening seed idx tree leaf 10 0 position (leafStep address opening position).1 _ rfl (by simpa [positionAt] using hpos) h.2
  refine ⟨hw.1.trans ?_, hw.2⟩
  rw [h.1]
  simp only [recoverOpening, nativeOpening_eq, climb_levels, foldFrom]

end RustCrypto.ForsBatch

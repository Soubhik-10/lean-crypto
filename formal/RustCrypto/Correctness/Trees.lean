module
public import RustCrypto.Correctness.Merkle
public import RustCrypto.Fors.Signing.Opening
public import Implementation.Algorithms
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs Sphincs.Verification Sphincs.KeyGenerationAndSigning RustCrypto.BuildRoot
local notation "π" => LeanVM.Semantics.keccakF1600

theorem xmss_fold_path (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (path : Nat → Digest) (hb : leaf.val < 2^(layerHeight layer))
    (hp : ∀ z < layerHeight layer, path z =
      levelNode (treeLevels (m := Id) π key layer tree) z ((leaf.val >>> z) ^^^ 1)) :
    treeFold (m := Id) π key.publicSeed layer tree leaf path (layerHeight layer)
      (otsPublicLeaf (m := Id) π key layer tree leaf) =
      levelNode (treeLevels (m := Id) π key layer tree) (layerHeight layer) 0 := by
  let leaves := fun i => otsPublicLeaf (m := Id) π key layer tree (leafOfNat i)
  let parent := fun h i => tweakableHash (m := Id) π key.publicSeed (.node layer tree h i)
  have hs : leafOfNat leaf.val = leaf := Fin.ext (Nat.mod_eq_of_lt leaf.isLt)
  have hc := climb_path leaves parent leaf.val path (layerHeight layer) (fun z hz => by
    rw [hp z hz,Nat.shiftRight_eq_div_pow]
    exact tree_levels_at key layer tree z _ (by omega) (sibling_in_range _ _ _ hz hb))
  rw [Nat.div_eq_of_lt hb] at hc
  simpa only [leaves, parent, hs, treeFold, tree_levels_root] using hc

theorem tree_recover_open (key : ExpandedKey) (idx : Index) (t : ForsTreeIndex) (leaf : ForsLeafIndex) :
    let opened := forsTreeOpen (m := Id) π key idx t leaf
    forsTreeRecover (m := Id) π key.publicSeed idx t leaf opened.2 = opened.1 := by
  let leaves := ForsSigning.leafValue key idx t
  let parent := ForsSigning.parentValue key idx t
  let path := fun z => if h : z < forsTreeHeight then merkleNode leaves parent z (siblingIndex leaf.val z) else 0
  have hs : forsLeafOfNat leaf.val = leaf := Fin.ext (Nat.mod_eq_of_lt leaf.isLt)
  have hc := climb_path leaves parent leaf.val path forsTreeHeight (fun z hz => by simp only [path,dite_eq_left hz])
  rw [Nat.div_eq_of_lt leaf.isLt] at hc
  rw [ForsSigning.open_recursive]
  unfold forsTreeRecover
  change foldPath (m := Id) (fun z => parent (z+1)) leaf.val path forsTreeHeight
    (forsLeafHash (m := Id) π key.publicSeed idx t leaf (forsSecrets (m := Id) π key idx t leaf)) = _
  have hl : leaves leaf.val = _ := congrArg (fun i => forsLeafHash (m := Id) π key.publicSeed idx t i
    (forsSecrets (m := Id) π key idx t i)) hs
  rw [← hl]
  exact hc

theorem fors_recover_sign (key : ExpandedKey) (idx : Index) (leaves : ForsTreeIndex → ForsLeafIndex) :
    let opened := forsOpen (m := Id) π key idx leaves
    forsRecover (m := Id) π key.publicSeed idx leaves opened.2 = opened.1 := by
  simp only [forsOpen, forsRecover, Bind.bind, Pure.pure, Implementation.sequenceFin_id]
  apply congrArg (forsPublicKey (m := Id) π key.publicSeed idx)
  funext t
  exact tree_recover_open key idx t (leaves t)
end RustCrypto.CanonicalCorrectness

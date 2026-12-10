module
public import RustCrypto.Fors.Signing.Nodes
public import RustCrypto.Tree.Build.RootBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
set_option maxRecDepth 4096
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.ForsPrimitives RustCrypto.BuildRoot
open Sphincs.KeyGenerationAndSigning (ExpandedKey forsSecrets forsTreeOpen levelNode merkleLevels)
open Sphincs (ForsLeafIndex ForsTreeIndex Index)

def leafValue (key : ExpandedKey) (idx : Index) (t : ForsTreeIndex) (i : Nat) :=
  Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed idx t
    (Sphincs.forsLeafOfNat i) (forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t (Sphincs.forsLeafOfNat i))

def parentValue (key : ExpandedKey) (idx : Index) (t : ForsTreeIndex) (h i : Nat) :=
  Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed (.forsNode idx t h i)

theorem open_recursive (key : ExpandedKey) (idx : Index) (t : ForsTreeIndex) (l : ForsLeafIndex) :
    let node := merkleNode (leafValue key idx t) (parentValue key idx t)
    forsTreeOpen (m := Id) LeanVM.Semantics.keccakF1600 key idx t l = (node 10 0,
      ⟨forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t l, fun z => node z.val (siblingIndex l.val z.val)⟩) := by
  let row := (List.range (2^Sphincs.forsTreeHeight)).map (leafValue key idx t)
  let levels := merkleLevels (m := Id) (parentValue key idx t) row Sphincs.forsTreeHeight
  have at_level (level index : Nat) (hl : level ≤ 10) (hi : index < 2^(10-level)) :
      levelNode levels level index = merkleNode (leafValue key idx t) (parentValue key idx t) level index := by
    simpa only [levels, merkleLevels, row, Sphincs.forsTreeHeight, merkleNode, Nat.zero_add] using
      level_at (leafValue key idx t) (parentValue key idx t) 10 0 level index hl hi
  have hm : (List.range (2^Sphincs.forsTreeHeight)).mapM (m := Id) (leafValue key idx t) = row := List.idRun_mapM
  unfold forsTreeOpen
  simp only [Bind.bind, Pure.pure]
  unfold leafValue at hm
  rw [hm]
  apply Prod.ext
  · exact at_level 10 0 (by decide) (by decide)
  · apply congrArg (Sphincs.ForsTreeOpening.mk (forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t l))
    funext z
    change levelNode levels z.val ((l.val >>> z.val) ^^^ 1) = _
    rw [Nat.shiftRight_eq_div_pow]
    exact at_level z.val _ (by have h : z.val < 10 := z.isLt; omega) (sibling_in_range 10 _ _ z.isLt l.isLt)

/-- A FORS tree returns the release's root, selected secret, and all ten authentication siblings. -/
theorem tree_open_statement (key : ExpandedKey) (idx : Index) (t : ForsTreeIndex) (l : ForsLeafIndex)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (target : U32) (path : Slice Node)
    (ht : target.val = l.val) (hlen : path.val.length = 10) (hpk : nativeNode seed = key.publicSeed)
    (hf : frame address seed idx) :
    let opening := forsTreeOpen (m := Id) LeanVM.Semantics.keccakF1600 key idx t l
    lean_sphincs.tree.build_tree address secret (kindAt key idx t 0) 10#u32 target path ⦃ out =>
      nativeNode out.1.1 = opening.1 ∧ nativeNode out.1.2 = opening.2.secret ∧
      out.2.2.val.map nativeNode = List.ofFn opening.2.path ∧ frame out.2.1 seed idx ⦄ := by
  dsimp only
  rw [open_recursive]
  let value := merkleNode (leafValue key idx t) (parentValue key idx t)
  have parent_ok (a : Address) (h i : U32) (left right : Node) (hp : 0 < h.val) (hh : h.val ≤ 10)
      (hi : i.val < 2^(10-h.val)) (hf : frame a seed idx)
      (hl : nativeNode left = value (h.val-1) (2*i.val)) (hr : nativeNode right = value (h.val-1) (2*i.val+1)) :
      lean_sphincs.tree.tree_parent a (kindAt key idx t ((i.val+1)*2^h.val)) h i left right ⦃ out =>
        nativeNode out.1 = value h.val i.val ∧ frame out.2 seed idx ⦄ := by
    apply WP.spec_mono (parent_statement key idx t a seed h i left right _ hh hi hpk hf)
    intro out hnode
    refine ⟨?_, hnode.2⟩
    rw [hnode.1, hl, hr]
    have hn (k : Nat) (hk : 0 < k) : value k i.val = parentValue key idx t k i.val
        (Sphincs.nodePayload (value (k-1) (2*i.val)) (value (k-1) (2*i.val+1))) := by
      cases k with
      | zero => omega
      | succ k => rfl
    exact (hn h.val hp).symm
  have nodes := subtree_path value (fun a => frame a seed idx) (kindAt key idx t) secret
    (fun a i hi hf => leaf_statement key idx t a seed secret i hi hpk hf) parent_ok
    10 address 10#u32 0#u32 target path rfl (by decide) (by decide) hf
  have selected := ForsStream.build_tree_secret key idx t l address secret (stepWord t.val)
    (stepWord (Sphincs.leafOfIndex 0 idx).val) target path ht
  have reduced : lean_sphincs.tree.build_tree address secret (kindAt key idx t 0) 10#u32 target path ⦃ out =>
      nativeNode out.1.1 = value 10 0 ∧ frame out.2.1 seed idx ∧
      out.2.2.val.map nativeNode = List.ofFn (fun z : Fin 10 => value z.val (siblingIndex l.val z.val)) ⦄ := by
    unfold lean_sphincs.tree.build_tree
    simp only [show (0#u32).val * 2^10 = 0 by decide] at nodes
    step with nodes as ⟨p, next, k, rest, hv, hframe, hk, hw⟩
    refine ⟨hv, hframe, ?_⟩
    rw [hw, patch_full_path _ _ _ _ (by rw [ht]; exact l.isLt) (by simpa only [List.length_map] using hlen), ht]
  apply WP.spec_mono (WP.spec_and reduced selected)
  rintro out ⟨⟨hroot, hframe, hpath⟩, hsecret⟩
  exact ⟨hroot, hsecret, hpath, hframe⟩
end RustCrypto.ForsSigning

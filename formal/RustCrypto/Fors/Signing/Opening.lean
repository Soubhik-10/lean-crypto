module
public import RustCrypto.Fors.Signing.Nodes
public import RustCrypto.Tree.Build.Levels
public import RustCrypto.Tree.Build.Root
public import RustCrypto.Tree.Build.RootCoverage
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
set_option maxRecDepth 4096
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.ForsPrimitives RustCrypto.BuildRoot
open Sphincs (Bytes SigningKey)

abbrev parentValue (key : SigningKey) (idx : Nat) (t : Nat) :=
  Sphincs.forsNode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed
    (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 t

def leafValue (key : SigningKey) (idx : Nat) (t : Nat) (i : Nat) : Bytes :=
  parentValue key idx t 0 i ((treeSecrets key idx t).getD i [])

def treeParts (key : SigningKey) (idx : Nat) (t : Nat) (l : Nat) : Bytes × Bytes × List Bytes :=
  let sk := treeSecrets key idx t
  let node := parentValue key idx t
  let leaves := sk.zipIdx.map fun (x,j) => node 0 j x
  let levels := Sphincs.merkleLevels (m := Id) node 10 leaves
  ((levels.getD 10 []).getD 0 [], sk.getD l [],
   (List.range 10).map fun z => (levels.getD z []).getD (siblingIndex l z) [])

set_option maxHeartbeats 2000000 in
theorem open_recursive (key : SigningKey) (idx : Nat) (t : Fin 16) (l : Fin 1024) :
    let node := merkleNode (leafValue key idx t) (parentValue key idx t)
    treeParts key idx t l = (node 10 0,(treeSecrets key idx t).getD l.val [],
      List.ofFn fun z : Fin 10 => node z.val (siblingIndex l.val z.val)) := by
  let sk := treeSecrets key idx t
  let f := parentValue key idx t
  have hs : sk.length = 1024 := by
    have h := Implementation.Shake256.read_length LeanVM.Semantics.keccakF1600
      (Implementation.Shake256.finalize (key.publicSeed ++ secretAddress idx t ++ key.seed)) (1024*18)
    simp only [Implementation.Shake256.read,Implementation.Shake256.finalize,Nat.zero_add,List.drop_zero] at h
    simp only [sk,treeSecrets,Sphincs.secrets,Sphincs.chunks,Sphincs.shake,Functor.map,
      Sphincs.valueBytes,List.length_map,List.length_range]
    rw [show (HashSig.OverPermutation.shake256 (m := Id) LeanVM.Semantics.keccakF1600
      (key.publicSeed ++ secretAddress idx t ++ key.seed) (1024*18)).length = 1024*18 from h]
  have hl : sk.zipIdx.map (fun (x,j) => f 0 j x) = (List.range (2^10)).map (leafValue key idx t) := by
    apply List.ext_getElem
    · simp [hs]
    · intro i hi hj
      have hi' : i < sk.length := by simpa using hi
      simp only [List.getElem_map,List.getElem_zipIdx,List.getElem_range,Nat.zero_add,leafValue]
      rw [List.getD_eq_getElem?_getD, getElem?_pos sk i hi', Option.getD_some]
  dsimp only [treeParts]
  rw [hl]
  refine Prod.ext (level_at _ _ 10 10 0 (by decide) (by decide)) (Prod.ext rfl ?_)
  apply List.ext_getElem
  · simp
  · intro i hi hj
    have hir : i < 10 := by simpa using hi
    simp only [List.getElem_map,List.getElem_range,List.getElem_ofFn]
    exact level_at _ _ 10 i _ (by omega) (sibling_in_range 10 i l.val hir l.isLt)

/-- A FORS tree returns the release's root, selected secret, and all ten authentication siblings. -/
theorem tree_open_statement (key : SigningKey) (idx : Nat) (t : Fin 16) (l : Fin 1024)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (target : U32) (path : Slice Node)
    (ht : target.val = l.val) (hlen : path.val.length = 10) (hpk : nativeNode seed = key.publicSeed)
    (hf : frame address seed idx) :
    let opening := treeParts key idx t l
    lean_sphincs.tree.build_tree address secret (kindAt key idx t 0) 10#u32 target path ⦃ out =>
      nativeNode out.1.1 = opening.1 ∧ nativeNode out.1.2 = opening.2.1 ∧
      out.2.2.val.map nativeNode = opening.2.2 ∧ frame out.2.1 seed idx ⦄ := by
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
        (value (k-1) (2*i.val) ++ value (k-1) (2*i.val+1)) := by
      cases k with
      | zero => omega
      | succ k => rfl
    exact (hn h.val hp).symm
  have nodes := subtree_path value (fun a => frame a seed idx) (kindAt key idx t) secret
    (fun a i hi hf => leaf_statement key idx t a seed secret i hi hpk hf) parent_ok
    10 address 10#u32 0#u32 target path rfl (by decide) (by decide) hf
  have selected := ForsStream.build_tree_secret key.publicSeed key.seed (secretAddress idx t) l address secret (stepWord t.val)
    (stepWord (Sphincs.position idx 0).2) target path ht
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

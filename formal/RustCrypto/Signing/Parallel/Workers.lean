module
public import RustCrypto.Signing.Parallel.Xmss
public import RustCrypto.Signing.Parallel.Schedule
public import RustCrypto.Tree.Build.Models
public import RustCrypto.Tree.Build.Path
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelWorkers
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

def zeroPath : Aeneas.Std.Array Node 10#usize :=
  Aeneas.Std.Array.repeat 10#usize (Aeneas.Std.Array.repeat 16#usize 0#u8)

@[step] theorem top_leaf_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (index : U32)
    (hseed : publicKey.val.take 16 = seed.val) :
    lean_sphincs.signing_tasks.top_leaf publicKey secret index ⦃ out =>
      nativeNode out = TopCache.value seed secret 0 index.val ⦄ := by
  unfold lean_sphincs.signing_tasks.top_leaf
  step with ContextFrame.context_frame_spec publicKey seed hseed as ⟨address,hframe⟩
  have htop := ContextFrame.set_tree_frame_spec address seed .bottom .top 0 0 hframe
  have hl : stepWord EthLib.Cryptography.Sphincs.Layer.top.toNat = 2#u32 := rfl
  have ht : treeWord 0 = 0#u64 := rfl
  simp only [hl,ht] at htop
  step with htop as ⟨topAddress,htopFrame⟩
  step with TreePrimitives.public_leaf_index_spec topAddress seed secret .top 0 index htopFrame
    as ⟨leaf,nextAddress,hleaf,hnextFrame⟩
  rw [TopCache.value_zero]
  exact hleaf

/-- The actual task preserves the canonical subtree root and exact patched path. -/
@[step] theorem xmss_subtree_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer)
    (tree : Nat) (index target : U32) (hseed : publicKey.val.take 16 = seed.val) (hindex : index.val < 16) :
    lean_sphincs.signing_tasks.xmss_subtree publicKey secret (stepWord layer.toNat) (treeWord tree) index target ⦃ out =>
      nativeNode out.1 = ParallelXmss.value seed secret layer tree 4 index.val ∧
      out.2.val.map nativeNode = BuildRoot.patch
        (BuildRoot.canonicalPath (BuildRoot.xmssModel seed secret layer tree) target.val)
        4 index.val target.val (zeroPath.val.map nativeNode) ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_subtree
  step with ContextFrame.context_frame_spec publicKey seed hseed as ⟨address,hframe⟩
  step with ContextFrame.set_tree_frame_spec address seed .bottom layer 0 tree hframe as ⟨treeAddress,htreeFrame⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO]
  step as ⟨pathSlice,restorePath,hpathSlice,hrestorePath⟩
  have hs : pathSlice.val = zeroPath.val := hpathSlice
  let model := BuildRoot.xmssModel seed secret layer tree
  have hsource := WP.spec_and
    (BuildRoot.xmss_subtree_root_ethlib_spec treeAddress seed secret layer tree 4#u32 index target pathSlice
      (by decide) (by scalar_tac) htreeFrame)
    (BuildRoot.build_subtree_path_spec model secret .Xmss
      (BuildRoot.xmss_leaf_contract seed secret layer tree) (BuildRoot.xmss_parent_contract seed secret layer tree)
      4 treeAddress 4#u32 index target pathSlice rfl (by decide) (by scalar_tac) htreeFrame)
  simp only [lean_sphincs.signing_tasks.SUBTREE_HEIGHT]
  step with hsource as ⟨pair,nextAddress,nextPath,hroot,hnextFrame,hpath,hnextFrameAgain⟩
  rcases pair with ⟨root,selected⟩
  have hlength : nextPath.val.length = 10 := by
    have hp := congrArg List.length hpath
    simp only [List.length_map,BuildRoot.patch_length] at hp
    rw [hp,hs]
    simp [zeroPath]
  have harray : (restorePath nextPath).val = nextPath.val := by
    rw [hrestorePath]
    apply Aeneas.Std.Array.from_slice_val
    simpa using hlength
  simp only [Aeneas.Std.uncurry,WP.spec_ok]
  constructor
  · simpa only [ParallelXmss.value] using hroot
  · rw [harray,hpath,hs]

theorem selected_subtree_path (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree target : Nat) (path : ParallelXmss.Path)
    (hpath : path.val.map nativeNode = BuildRoot.patch
      (BuildRoot.canonicalPath (BuildRoot.xmssModel seed secret layer tree) target)
      4 (target/16) target (zeroPath.val.map nativeNode)) :
    ParallelXmss.pathValid path seed secret layer tree target 4 := by
  intro level hlevel
  have hcovered : BuildRoot.covered 4 (target/16) target level := by
    refine ⟨by omega,?_⟩
    unfold BuildRoot.siblingIndex
    simpa using ParallelSchedule.sibling_stays_in_chunk target 4 level hlevel
  have hleft : level < (path.val.map nativeNode).length := by simp; scalar_tac
  have hright : level < (BuildRoot.patch
      (BuildRoot.canonicalPath (BuildRoot.xmssModel seed secret layer tree) target)
      4 (target/16) target (zeroPath.val.map nativeNode)).length := by
    simp [BuildRoot.patch,zeroPath]
    omega
  have hv := congrArg (fun values => values[level]!) hpath
  rw [getElem!_pos _ level hleft,getElem!_pos _ level hright] at hv
  simp only [List.getElem_map,BuildRoot.patch,List.getElem_mapIdx,ite_eq_left hcovered] at hv
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos path.val level (by scalar_tac)]
  simpa only [BuildRoot.canonicalPath,BuildRoot.xmssModel,BuildRoot.siblingIndex,ParallelXmss.value,
    EthLib.Cryptography.Sphincs.node,EthLib.Cryptography.Merkle.node] using hv

/-- Selecting the chunk containing the target supplies precisely the low path required by the merge. -/
@[step] theorem selected_xmss_subtree_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer)
    (tree : Nat) (index target : U32) (hseed : publicKey.val.take 16 = seed.val)
    (htarget : target.val < 256) (hindex : index.val = target.val/16) :
    lean_sphincs.signing_tasks.xmss_subtree publicKey secret (stepWord layer.toNat) (treeWord tree) index target ⦃ out =>
      nativeNode out.1 = ParallelXmss.value seed secret layer tree 4 index.val ∧
      ParallelXmss.pathValid out.2 seed secret layer tree target.val 4 ⦄ := by
  apply WP.spec_mono (xmss_subtree_ethlib_spec publicKey seed secret layer tree index target hseed (by omega))
  intro out hout
  refine ⟨hout.1,?_⟩
  apply selected_subtree_path seed secret layer tree target.val out.2
  simpa only [hindex] using hout.2

end RustCrypto.ParallelWorkers

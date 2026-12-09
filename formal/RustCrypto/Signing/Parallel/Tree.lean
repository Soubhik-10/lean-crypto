module
public import RustCrypto.Tree.Cache.New
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelTree
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.TopCache
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Leaves := Aeneas.Std.Array Node 1024#usize

@[step] theorem task_top_leaves_spec : lean_sphincs.signing_tasks.TOP_LEAVES ⦃ out => out = 1024#usize ⦄ := by
  simpa only [lean_sphincs.signing_tasks.TOP_LEAVES, lean_sphincs.tree.TOP_LEAVES] using top_leaves_spec

@[step] theorem copy_leaf_body_spec (leaves : Leaves) (nodes : Nodes) (index : Usize)
    (hindex : index.val < 1024) :
    lean_sphincs.signing_tasks.top_from_leaves_loop0.body leaves nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          ∃ (leaf : Node) (slot : Usize), slot.val = 1024+index.val ∧ nextNodes = nodes.set slot leaf ∧
            leaf = leaves[index.val]! ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop0.body
  step with task_top_leaves_spec as ⟨limit,hlimit⟩
  rw [hlimit]
  have hrun : index < 1024#usize := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨leaf,hleaf⟩
  have hl : leaf = leaves[index.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos leaves.val index.val (by scalar_tac)]
    exact hleaf
  step as ⟨slot,hslot⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextIndex,hnextIndex⟩
  exact ⟨hnextIndex,leaf,slot,hslot,hnextNodes,hl⟩

@[step] theorem copy_leaves_spec (leaves : Leaves) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize)
    (hleaves : ∀ j < 1024, nativeNode (leaves[j]!) = value seed secret 0 j) :
    lean_sphincs.signing_tasks.top_from_leaves_loop0 leaves nodes 0#usize ⦃ out =>
      levelValid out seed secret 0 ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop0
  apply loop.spec_decr_nat
    (fun state : Nodes × Usize => 1024-state.2.val)
    (fun state => state.2.val ≤ 1024 ∧
      ∀ j < state.2.val, nativeNode (state.1[1024+j]!) = value seed secret 0 j)
  · rintro ⟨currentNodes,currentIndex⟩ ⟨hbound,hvalues⟩
    dsimp only at hbound hvalues
    dsimp only
    by_cases hrun : currentIndex.val < 1024
    · apply WP.spec_mono (copy_leaf_body_spec leaves currentNodes currentIndex hrun)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextNodes,nextIndex⟩
        rcases hresult with ⟨hnext,leaf,slot,hslot,hnodes,hleaf⟩
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro j hj
        rw [hnodes,array_set_read currentNodes slot leaf (1024+j) (show 1024+j < 2048 by omega)]
        by_cases heq : j = currentIndex.val
        · have hs : 1024+j = slot.val := by omega
          rw [ite_eq_left hs,hleaf,heq]
          exact hleaves currentIndex.val hrun
        · have hs : 1024+j ≠ slot.val := by omega
          simp only [ite_eq_right hs]
          exact hvalues j (by omega)
    · have hc : currentIndex.val = 1024 := by omega
      unfold lean_sphincs.signing_tasks.top_from_leaves_loop0.body
      step with task_top_leaves_spec as ⟨limit,hlimit⟩
      rw [hlimit]
      have hstop : ¬currentIndex < 1024#usize := by scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok]
      intro j hj
      exact hvalues j (by simpa only [hc,width_zero] using hj)
  · refine ⟨by scalar_tac,?_⟩
    intro j hj
    scalar_tac

@[step] theorem top_parent_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (height width index : Usize) (hheight : height.val ≤ 10) (hwidth : width.val ≤ 512)
    (hindex : index.val < width.val) (hframe : TreePrimitives.frame address seed .top 0) :
    lean_sphincs.signing_tasks.top_from_leaves_loop1_loop0.body width height address nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          TreePrimitives.frame nextAddress seed .top 0 ∧
          ∃ (root : Node) (slot : Usize), slot.val = width.val+index.val ∧ nextNodes = nodes.set slot root ∧
            nativeNode root = EthLib.Cryptography.Sphincs.nodeHash EthLib.Cryptography.Sphincs.hashId
              (nativeNode seed) .top 0 ⟨height.val,index.val⟩
              (nativeNode (nodes[2*(width.val+index.val)]!)) (nativeNode (nodes[2*(width.val+index.val)+1]!)) ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop1_loop0.body
  have hrun : index < width := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨slot,hslot⟩
  step as ⟨height32,hheight32⟩
  step as ⟨index32,hindex32⟩
  have hh : height32.val = height.val := by scalar_tac
  have hi : index32.val = index.val := by scalar_tac
  step as ⟨leftIndex,hleftIndex⟩
  have hlv : leftIndex.val = 2*(width.val+index.val) := by scalar_tac
  step as ⟨left,hleft⟩
  have hl : left = nodes[2*(width.val+index.val)]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(width.val+index.val)) (by scalar_tac)]
    simpa only [hlv] using hleft
  step as ⟨rightIndex,hrightIndex⟩
  have hrv : rightIndex.val = 2*(width.val+index.val)+1 := by scalar_tac
  step as ⟨right,hright⟩
  have hr : right = nodes[2*(width.val+index.val)+1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(width.val+index.val)+1) (by scalar_tac)]
    simpa only [hrv] using hright
  step with TreePrimitives.xmss_parent_spec address seed .top 0 height32 index32 left right hframe
    as ⟨root,nextAddress,hroot,hnextFrame⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextIndex,hnextIndex⟩
  refine ⟨hnextIndex,hnextFrame,root,slot,hslot,hnextNodes,?_⟩
  simpa only [hh,hi,hl,hr] using hroot

@[step] theorem top_parent_loop_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (height limit : Usize)
    (hpos : 0 < height.val) (hheight : height.val ≤ 10) (hwidth : limit.val = width height.val)
    (hframe : TreePrimitives.frame address seed .top 0)
    (hlower : ∀ level < height.val, levelValid nodes seed secret level) :
    lean_sphincs.signing_tasks.top_from_leaves_loop1_loop0 address nodes limit height 0#usize ⦃ out =>
      TreePrimitives.frame out.1 seed .top 0 ∧ validThrough out.2 seed secret height.val ⦄ := by
  have hlimit : limit.val ≤ 512 := by rw [hwidth]; exact parent_width_bound height.val hpos hheight
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop1_loop0
  apply loop.spec_decr_nat
    (fun state : Address × Nodes × Usize => limit.val-state.2.2.val)
    (fun state => state.2.2.val ≤ limit.val ∧ TreePrimitives.frame state.1 seed .top 0 ∧
      (∀ level < height.val, levelValid state.2.1 seed secret level) ∧
      ∀ j < state.2.2.val, nativeNode (state.2.1[width height.val+j]!) = value seed secret height.val j)
  · rintro ⟨currentAddress,currentNodes,currentIndex⟩ ⟨hbound,hcurrentFrame,hcurrentLevels,hcurrentValues⟩
    dsimp only at hbound hcurrentFrame hcurrentLevels hcurrentValues
    dsimp only
    by_cases hrun : currentIndex.val < limit.val
    · apply WP.spec_mono (top_parent_body_spec currentAddress currentNodes seed height limit currentIndex hheight hlimit hrun hcurrentFrame)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextNodes,nextIndex⟩
        rcases hresult with ⟨hnext,hnextFrame,root,slot,hslot,hnodes,hroot⟩
        rw [hwidth] at hslot hroot
        have hindex : currentIndex.val < width height.val := by simpa only [hwidth] using hrun
        have hcanonical : nativeNode root = value seed secret height.val currentIndex.val :=
          hroot.trans (cached_parent_value currentNodes seed secret height.val currentIndex.val hpos hheight hindex hcurrentLevels)
        dsimp only
        refine ⟨⟨by omega,hnextFrame,?_,?_⟩,by omega⟩
        · intro level hlevel
          rw [hnodes]
          exact update_preserves_lower currentNodes root seed secret height.val currentIndex.val level slot
            hpos hheight hindex hlevel hslot (hcurrentLevels level hlevel)
        · intro j hj
          have hw := width_bounded height.val
          rw [hnodes,array_set_read currentNodes slot root (width height.val+j)
            (show width height.val+j < 2048 by omega)]
          by_cases heq : j = currentIndex.val
          · have hs : width height.val+j = slot.val := by omega
            rw [ite_eq_left hs]
            simpa only [heq] using hcanonical
          · have hs : width height.val+j ≠ slot.val := by omega
            simp only [ite_eq_right hs]
            exact hcurrentValues j (by omega)
    · have hc : currentIndex.val = limit.val := by omega
      have hstop : ¬currentIndex < limit := by scalar_tac
      simp only [lean_sphincs.signing_tasks.top_from_leaves_loop1_loop0.body,ite_eq_right hstop,WP.spec_ok]
      refine ⟨hcurrentFrame,?_⟩
      intro level hlevel
      by_cases heq : level = height.val
      · subst level
        intro j hj
        exact hcurrentValues j (by simpa only [hc,hwidth] using hj)
      · exact hcurrentLevels level (by omega)
  · refine ⟨by scalar_tac,hframe,hlower,?_⟩
    intro j hj
    scalar_tac

@[step] theorem top_levels_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (limit height : Usize)
    (hheight : height.val < 10) (hlimit : limit.val = width (height.val+1))
    (hframe : TreePrimitives.frame address seed .top 0) (hvalid : validThrough nodes seed secret height.val) :
    lean_sphincs.signing_tasks.top_from_leaves_loop1.body address nodes limit height ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextWidth,nextHeight) => nextHeight.val = height.val+1 ∧
          TreePrimitives.frame nextAddress seed .top 0 ∧ validThrough nextNodes seed secret nextHeight.val ∧
          (nextHeight.val < 10 → nextWidth.val = width (nextHeight.val+1)) ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop1.body
  step with KeyGen.max_tree_height_spec as ⟨maxHeight,hmaxHeight⟩
  rw [hmaxHeight]
  have hrun : height < 10#usize := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨nextHeight,hnextHeight⟩
  have hnextWidth : limit.val = width nextHeight.val := by simpa only [hnextHeight] using hlimit
  have hlower : ∀ level < nextHeight.val, levelValid nodes seed secret level := by
    intro level hlevel
    exact hvalid level (by omega)
  step with top_parent_loop_spec address nodes seed secret nextHeight limit (by omega) (by omega)
    hnextWidth hframe hlower as ⟨nextAddress,nextNodes,hnextFrame,hnextValid⟩
  have hbits := System.Platform.le_numBits
  step as ⟨nextWidth,hshift⟩
  refine ⟨hnextHeight,hnextFrame,hnextValid,?_⟩
  intro hnextSmall
  have hdiv : nextWidth.val = limit.val/2 := by
    norm_num [Nat.shiftRight_eq_div_pow] at hshift
    scalar_tac
  have hs := width_succ nextHeight.val hnextSmall
  omega

@[step] theorem top_levels_loop_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (limit : Usize) (hlimit : limit.val = 512)
    (hframe : TreePrimitives.frame address seed .top 0) (hleaves : levelValid nodes seed secret 0) :
    lean_sphincs.signing_tasks.top_from_leaves_loop1 address nodes limit 0#usize ⦃ out =>
      validThrough out seed secret 10 ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves_loop1
  apply loop.spec_decr_nat
    (fun state : Address × Nodes × Usize × Usize => 10-state.2.2.2.val)
    (fun state => state.2.2.2.val ≤ 10 ∧ TreePrimitives.frame state.1 seed .top 0 ∧
      validThrough state.2.1 seed secret state.2.2.2.val ∧
      (state.2.2.2.val < 10 → state.2.2.1.val = width (state.2.2.2.val+1)))
  · rintro ⟨currentAddress,currentNodes,currentWidth,currentHeight⟩ ⟨hbound,hcurrentFrame,hcurrentValid,hcurrentWidth⟩
    dsimp only at hbound hcurrentFrame hcurrentValid hcurrentWidth
    dsimp only
    by_cases hrun : currentHeight.val < 10
    · apply WP.spec_mono (top_levels_body_spec currentAddress currentNodes seed secret currentWidth currentHeight hrun
        (hcurrentWidth hrun) hcurrentFrame hcurrentValid)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextNodes,nextWidth,nextHeight⟩
        rcases hresult with ⟨hnext,hnextFrame,hnextValid,hnextWidth⟩
        dsimp only
        exact ⟨⟨by omega,hnextFrame,hnextValid,hnextWidth⟩,by omega⟩
    · have hc : currentHeight.val = 10 := by omega
      unfold lean_sphincs.signing_tasks.top_from_leaves_loop1.body
      step with KeyGen.max_tree_height_spec as ⟨maxHeight,hmaxHeight⟩
      rw [hmaxHeight]
      have hstop : ¬currentHeight < 10#usize := by scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok]
      simpa only [hc] using hcurrentValid
  · refine ⟨by scalar_tac,hframe,?_,?_⟩
    · intro level hlevel
      have heq : level = 0 := by scalar_tac
      simpa only [heq] using hleaves
    · intro h
      change limit.val = 512
      exact hlimit

/-- Ordered canonical leaf results build exactly the canonical complete top cache. -/
@[step] theorem top_from_leaves_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (leaves : Leaves)
    (hseed : publicKey.val.take 16 = seed.val)
    (hleaves : ∀ j < 1024, nativeNode (leaves[j]!) = value seed secret 0 j) :
    lean_sphincs.signing_tasks.top_from_leaves publicKey leaves ⦃ out =>
      validThrough out.nodes seed secret 10 ⦄ := by
  unfold lean_sphincs.signing_tasks.top_from_leaves
  step with ContextFrame.context_frame_spec publicKey seed hseed as ⟨address,hframe⟩
  have htop := ContextFrame.set_tree_frame_spec address seed .bottom .top 0 0 hframe
  have hl : stepWord EthLib.Cryptography.Sphincs.Layer.top.toNat = 2#u32 := rfl
  have ht : treeWord 0 = 0#u64 := rfl
  simp only [hl,ht] at htop
  step with htop as ⟨topAddress,htopFrame⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  let initial : Nodes := Aeneas.Std.Array.repeat 2048#usize (Aeneas.Std.Array.repeat 16#usize 0#u8)
  step with copy_leaves_spec leaves initial seed secret hleaves as ⟨nodes,hcopied⟩
  step with task_top_leaves_spec as ⟨limit,hlimit⟩
  rw [hlimit]
  step as ⟨limitWidth,hlimitWidth⟩
  have hw : limitWidth.val = 512 := by scalar_tac
  step with top_levels_loop_spec topAddress nodes seed secret limitWidth hw htopFrame hcopied
    as ⟨finalNodes,hfinalNodes⟩
  exact hfinalNodes

end RustCrypto.ParallelTree

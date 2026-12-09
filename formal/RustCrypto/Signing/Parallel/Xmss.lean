module
public import RustCrypto.Signing.Parallel.Tree
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelXmss
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

abbrev Nodes := Aeneas.Std.Array Node 32#usize
abbrev Roots := Aeneas.Std.Array Node 16#usize
abbrev Path := Aeneas.Std.Array Node 10#usize

def width (height : Nat) : Nat := if height ≤ 8 then 2^(8-height) else 0

@[irreducible] def value (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height index : Nat) : EthLib.Cryptography.Sphincs.Digest :=
  EthLib.Cryptography.Sphincs.node EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
    (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret))
    layer tree height index

theorem value_succ (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height index : Nat) :
    value seed secret layer tree (height+1) index =
      EthLib.Cryptography.Sphincs.nodeHash EthLib.Cryptography.Sphincs.hashId (nativeNode seed) layer tree
        ⟨height+1,index⟩ (value seed secret layer tree height (2*index))
        (value seed secret layer tree height (2*index+1)) := by
  unfold value EthLib.Cryptography.Sphincs.node EthLib.Cryptography.Merkle.node
  rfl

def levelValid (nodes : Nodes) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height : Nat) : Prop :=
  ∀ index < width height, nativeNode (nodes[width height+index]!) = value seed secret layer tree height index

def validThrough (nodes : Nodes) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height : Nat) : Prop :=
  ∀ level, 4 ≤ level → level ≤ height → levelValid nodes seed secret layer tree level

def pathValid (path : Path) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree target count : Nat) : Prop :=
  ∀ level < count, nativeNode (path[level]!) =
    value seed secret layer tree level ((target / 2^level) ^^^ 1)

theorem width_four : width 4 = 16 := by decide
theorem width_five : width 5 = 8 := by decide
theorem width_eight : width 8 = 1 := by decide
theorem width_nine : width 9 = 0 := by decide

theorem width_bound (height : Nat) (hlower : 4 ≤ height) : width height ≤ 16 := by
  by_cases hheight : height ≤ 8
  · simp only [width,ite_eq_left hheight]
    have hp : 2^(8-height) ≤ 2^4 := Nat.pow_le_pow_right (by decide) (by omega)
    norm_num at hp
    exact hp
  · simp [width,hheight]

theorem width_succ (height : Nat) (hheight : height < 8) : width height = 2*width (height+1) := by
  have he : 8-height = (8-(height+1))+1 := by omega
  simp only [width,ite_eq_left (show height ≤ 8 by omega),ite_eq_left (show height+1 ≤ 8 by omega)]
  rw [he,Nat.pow_succ]
  omega

theorem width_previous (height : Nat) (hpos : 0 < height) (hheight : height ≤ 8) :
    width (height-1) = 2*width height := by
  have hs := width_succ (height-1) (by omega)
  have he : height-1+1 = height := by omega
  simpa only [he] using hs

theorem width_antitone (a b : Nat) (hab : a ≤ b) (hb : b ≤ 8) : width b ≤ width a := by
  simp only [width,ite_eq_left hb,ite_eq_left (show a ≤ 8 by omega)]
  exact Nat.pow_le_pow_right (by decide) (by omega)

theorem width_shift (height : Nat) (hheight : height ≤ 8) : width height / 2 = width (height+1) := by
  by_cases hsmall : height < 8
  · have hs := width_succ height hsmall
    omega
  · have he : height = 8 := by omega
    simp [he,width]

theorem sibling_bound (target level : Nat) (htarget : target < 256) (hlevel : level < 8) :
    (target/2^level) ^^^ 1 < width level := by
  have he : level+(8-level) = 8 := by omega
  have hone : 1 < 2^(8-level) := by
    have hp : 2^1 ≤ 2^(8-level) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hz : ((target/2^level) ^^^ 1) / 2^(8-level) = 0 := by
    rw [Nat.xor_div_two_pow,Nat.div_div_eq_div_mul,←Nat.pow_add,he]
    rw [show target/2^8 = 0 from Nat.div_eq_of_lt htarget,Nat.div_eq_of_lt hone]
    rfl
  have hp : 0 < 2^(8-level) := Nat.pow_pos (by decide)
  simp only [width,ite_eq_left (show level ≤ 8 by omega)]
  have hm := Nat.mod_lt ((target/2^level) ^^^ 1) hp
  have hd := Nat.mod_add_div ((target/2^level) ^^^ 1) (2^(8-level))
  simp only [hz,Nat.mul_zero,Nat.add_zero] at hd
  omega

theorem update_preserves_lower (nodes : Nodes) (root seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height index level : Nat) (slot : Usize)
    (hheight : 5 ≤ height) (hmax : height ≤ 8) (hindex : index < width height)
    (hlevel : 4 ≤ level) (hbelow : level < height) (hslot : slot.val = width height+index)
    (hvalid : levelValid nodes seed secret layer tree level) :
    levelValid (nodes.set slot root) seed secret layer tree level := by
  intro j hj
  have hb := width_bound level hlevel
  have hprev := width_previous height (by omega) hmax
  have hmono := width_antitone level (height-1) (by omega) (by omega)
  have hneq : width level+j ≠ slot.val := by omega
  rw [RustCrypto.TopCache.array_set_read nodes slot root (width level+j)
    (show width level+j < 32 by omega),ite_eq_right hneq]
  exact hvalid j hj

theorem cached_parent_value (nodes : Nodes) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree height index : Nat)
    (hheight : 5 ≤ height) (hmax : height ≤ 8) (hindex : index < width height)
    (hlower : ∀ level, 4 ≤ level → level < height → levelValid nodes seed secret layer tree level) :
    EthLib.Cryptography.Sphincs.nodeHash EthLib.Cryptography.Sphincs.hashId (nativeNode seed) layer tree
      ⟨height,index⟩ (nativeNode (nodes[2*(width height+index)]!))
      (nativeNode (nodes[2*(width height+index)+1]!)) = value seed secret layer tree height index := by
  have hp := width_previous height (by omega) hmax
  have hl : nativeNode (nodes[2*(width height+index)]!) = value seed secret layer tree (height-1) (2*index) := by
    have he : 2*(width height+index) = width (height-1)+2*index := by omega
    rw [he]
    exact hlower (height-1) (by omega) (by omega) (2*index) (by omega)
  have hr : nativeNode (nodes[2*(width height+index)+1]!) = value seed secret layer tree (height-1) (2*index+1) := by
    have he : 2*(width height+index)+1 = width (height-1)+(2*index+1) := by omega
    rw [he]
    exact hlower (height-1) (by omega) (by omega) (2*index+1) (by omega)
  rw [hl,hr]
  have he : height-1+1 = height := by omega
  simpa only [he] using (value_succ seed secret layer tree (height-1) index).symm

@[step] theorem copy_root_body_spec (roots : Roots) (nodes : Nodes) (index : Usize)
    (hindex : index.val < 16) :
    lean_sphincs.signing_tasks.xmss_finish_loop0.body roots nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          ∃ (root : Node) (slot : Usize), slot.val = 16+index.val ∧ nextNodes = nodes.set slot root ∧
            root = roots[index.val]! ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish_loop0.body
  have hrun : index < 16#usize := by scalar_tac
  simp only [lean_sphincs.signing_tasks.LOWER_SUBTREES,ite_eq_left hrun]
  step as ⟨root,hroot⟩
  have hr : root = roots[index.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos roots.val index.val (by scalar_tac)]
    exact hroot
  step as ⟨slot,hslot⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextIndex,hnextIndex⟩
  exact ⟨hnextIndex,root,slot,hslot,hnextNodes,hr⟩

@[step] theorem copy_roots_spec (roots : Roots) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer) (tree : Nat)
    (hroots : ∀ j < 16, nativeNode (roots[j]!) = value seed secret layer tree 4 j) :
    lean_sphincs.signing_tasks.xmss_finish_loop0 roots nodes 0#usize ⦃ out =>
      levelValid out seed secret layer tree 4 ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish_loop0
  apply loop.spec_decr_nat
    (fun state : Nodes × Usize => 16-state.2.val)
    (fun state => state.2.val ≤ 16 ∧
      ∀ j < state.2.val, nativeNode (state.1[16+j]!) = value seed secret layer tree 4 j)
  · rintro ⟨currentNodes,currentIndex⟩ ⟨hbound,hvalues⟩
    dsimp only at hbound hvalues
    dsimp only
    by_cases hrun : currentIndex.val < 16
    · apply WP.spec_mono (copy_root_body_spec roots currentNodes currentIndex hrun)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextNodes,nextIndex⟩
        rcases hresult with ⟨hnext,root,slot,hslot,hnodes,hroot⟩
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro j hj
        rw [hnodes,RustCrypto.TopCache.array_set_read currentNodes slot root (16+j) (show 16+j < 32 by omega)]
        by_cases heq : j = currentIndex.val
        · have hs : 16+j = slot.val := by omega
          rw [ite_eq_left hs,hroot,heq]
          exact hroots currentIndex.val hrun
        · have hs : 16+j ≠ slot.val := by omega
          simp only [ite_eq_right hs]
          exact hvalues j (by omega)
    · have hc : currentIndex.val = 16 := by omega
      unfold lean_sphincs.signing_tasks.xmss_finish_loop0.body
      have hstop : ¬currentIndex < 16#usize := by scalar_tac
      simp only [lean_sphincs.signing_tasks.LOWER_SUBTREES,ite_eq_right hstop,WP.spec_ok]
      intro j hj
      exact hvalues j (by simpa only [hc,width_four] using hj)
  · refine ⟨by scalar_tac,?_⟩
    intro j hj
    scalar_tac

@[step] theorem parent_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree : Nat)
    (height : U32) (limit index : Usize) (_hheight : height.val ≤ 8) (hlimit : limit.val ≤ 8)
    (hindex : index.val < limit.val) (hframe : TreePrimitives.frame address seed layer tree) :
    lean_sphincs.signing_tasks.xmss_finish_loop1_loop0.body limit height address nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          TreePrimitives.frame nextAddress seed layer tree ∧
          ∃ (root : Node) (slot : Usize), slot.val = limit.val+index.val ∧ nextNodes = nodes.set slot root ∧
            nativeNode root = EthLib.Cryptography.Sphincs.nodeHash EthLib.Cryptography.Sphincs.hashId
              (nativeNode seed) layer tree ⟨height.val,index.val⟩
              (nativeNode (nodes[2*(limit.val+index.val)]!)) (nativeNode (nodes[2*(limit.val+index.val)+1]!)) ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish_loop1_loop0.body
  have hrun : index < limit := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨slot,hslot⟩
  step as ⟨index32,hindex32⟩
  have hi : index32.val = index.val := by scalar_tac
  step as ⟨leftIndex,hleftIndex⟩
  have hlv : leftIndex.val = 2*(limit.val+index.val) := by scalar_tac
  step as ⟨left,hleft⟩
  have hl : left = nodes[2*(limit.val+index.val)]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(limit.val+index.val)) (by scalar_tac)]
    simpa only [hlv] using hleft
  step as ⟨rightIndex,hrightIndex⟩
  have hrv : rightIndex.val = 2*(limit.val+index.val)+1 := by scalar_tac
  step as ⟨right,hright⟩
  have hr : right = nodes[2*(limit.val+index.val)+1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(limit.val+index.val)+1) (by scalar_tac)]
    simpa only [hrv] using hright
  step with TreePrimitives.xmss_parent_spec address seed layer tree height index32 left right hframe
    as ⟨root,nextAddress,hroot,hnextFrame⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextIndex,hnextIndex⟩
  refine ⟨hnextIndex,hnextFrame,root,slot,hslot,hnextNodes,?_⟩
  simpa only [hi,hl,hr] using hroot

@[step] theorem parent_loop_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer) (tree : Nat)
    (height : U32) (limit : Usize) (hmin : 5 ≤ height.val) (hmax : height.val ≤ 8)
    (hwidth : limit.val = width height.val) (hframe : TreePrimitives.frame address seed layer tree)
    (hlower : ∀ level, 4 ≤ level → level < height.val → levelValid nodes seed secret layer tree level) :
    lean_sphincs.signing_tasks.xmss_finish_loop1_loop0 address nodes limit height 0#usize ⦃ out =>
      TreePrimitives.frame out.1 seed layer tree ∧ validThrough out.2 seed secret layer tree height.val ⦄ := by
  have hlimit : limit.val ≤ 8 := by
    have hp := width_previous height.val (by omega) hmax
    have hb := width_bound (height.val-1) (by omega)
    rw [hwidth]
    omega
  unfold lean_sphincs.signing_tasks.xmss_finish_loop1_loop0
  apply loop.spec_decr_nat
    (fun state : Address × Nodes × Usize => limit.val-state.2.2.val)
    (fun state => state.2.2.val ≤ limit.val ∧ TreePrimitives.frame state.1 seed layer tree ∧
      (∀ level, 4 ≤ level → level < height.val → levelValid state.2.1 seed secret layer tree level) ∧
      ∀ j < state.2.2.val, nativeNode (state.2.1[width height.val+j]!) = value seed secret layer tree height.val j)
  · rintro ⟨currentAddress,currentNodes,currentIndex⟩ ⟨hbound,hcurrentFrame,hcurrentLevels,hcurrentValues⟩
    dsimp only at hbound hcurrentFrame hcurrentLevels hcurrentValues
    dsimp only
    by_cases hrun : currentIndex.val < limit.val
    · apply WP.spec_mono (parent_body_spec currentAddress currentNodes seed layer tree height limit currentIndex hmax hlimit hrun hcurrentFrame)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextNodes,nextIndex⟩
        rcases hresult with ⟨hnext,hnextFrame,root,slot,hslot,hnodes,hroot⟩
        rw [hwidth] at hslot hroot
        have hindex : currentIndex.val < width height.val := by simpa only [hwidth] using hrun
        have hcanonical : nativeNode root = value seed secret layer tree height.val currentIndex.val :=
          hroot.trans (cached_parent_value currentNodes seed secret layer tree height.val currentIndex.val hmin hmax hindex hcurrentLevels)
        dsimp only
        refine ⟨⟨by omega,hnextFrame,?_,?_⟩,by omega⟩
        · intro level hlevel hbelow
          rw [hnodes]
          exact update_preserves_lower currentNodes root seed secret layer tree height.val currentIndex.val level slot
            hmin hmax hindex hlevel hbelow hslot (hcurrentLevels level hlevel hbelow)
        · intro j hj
          have hw := width_bound height.val (by omega)
          rw [hnodes,RustCrypto.TopCache.array_set_read currentNodes slot root (width height.val+j)
            (show width height.val+j < 32 by omega)]
          by_cases heq : j = currentIndex.val
          · have hs : width height.val+j = slot.val := by omega
            rw [ite_eq_left hs]
            simpa only [heq] using hcanonical
          · have hs : width height.val+j ≠ slot.val := by omega
            simp only [ite_eq_right hs]
            exact hcurrentValues j (by omega)
    · have hc : currentIndex.val = limit.val := by omega
      have hstop : ¬currentIndex < limit := by scalar_tac
      simp only [lean_sphincs.signing_tasks.xmss_finish_loop1_loop0.body,ite_eq_right hstop,WP.spec_ok]
      refine ⟨hcurrentFrame,?_⟩
      intro level hlevel hbelow
      by_cases heq : level = height.val
      · subst level
        intro j hj
        exact hcurrentValues j (by simpa only [hc,hwidth] using hj)
      · exact hcurrentLevels level hlevel (by omega)
  · refine ⟨by scalar_tac,hframe,hlower,?_⟩
    intro j hj
    scalar_tac

def tailValid (path original : Path) : Prop := ∀ j, 8 ≤ j → j < 10 → path[j]! = original[j]!

theorem path_update_valid (path : Path) (seed root : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (tree target height : Nat) (slot : Usize)
    (hheight : height < 8) (hslot : slot.val = height)
    (hpath : pathValid path seed secret layer tree target height)
    (hroot : nativeNode root = value seed secret layer tree height ((target/2^height) ^^^ 1)) :
    pathValid (path.set slot root) seed secret layer tree target (height+1) := by
  intro j hj
  rw [RustCrypto.TopCache.array_set_read path slot root j (show j < 10 by omega)]
  by_cases he : j = height
  · have hs : j = slot.val := by omega
    rw [ite_eq_left hs,he]
    exact hroot
  · have hs : j ≠ slot.val := by omega
    rw [ite_eq_right hs]
    exact hpath j (by omega)

theorem tail_update_valid (path original : Path) (root : Node) (slot : Usize)
    (hslot : slot.val < 8) (htail : tailValid path original) : tailValid (path.set slot root) original := by
  intro j hj hmax
  rw [RustCrypto.TopCache.array_set_read path slot root j hmax,ite_eq_right (by omega)]
  exact htail j hj hmax

@[step] theorem levels_body_spec (target : U32) (path original : Path) (address : Address) (nodes : Nodes)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer) (tree : Nat)
    (limit : Usize) (height : U32) (htarget : target.val < 256) (hmin : 5 ≤ height.val) (hmax : height.val ≤ 8)
    (hlimit : limit.val = width height.val) (hframe : TreePrimitives.frame address seed layer tree)
    (hvalid : validThrough nodes seed secret layer tree (height.val-1))
    (hpath : pathValid path seed secret layer tree target.val (min height.val 8))
    (htail : tailValid path original) :
    lean_sphincs.signing_tasks.xmss_finish_loop1.body target path address nodes limit height ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextPath,nextAddress,nextNodes,nextWidth,nextHeight) => nextHeight.val = height.val+1 ∧
          TreePrimitives.frame nextAddress seed layer tree ∧
          validThrough nextNodes seed secret layer tree height.val ∧
          pathValid nextPath seed secret layer tree target.val (min (height.val+1) 8) ∧
          tailValid nextPath original ∧ nextWidth.val = width (height.val+1) ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish_loop1.body
  have hwidthpos : 0 < width height.val := by
    simp only [width,ite_eq_left hmax]
    exact Nat.pow_pos (by decide)
  have hrun : limit > 0#usize := by scalar_tac
  simp only [ite_eq_left hrun]
  have hlower : ∀ level, 4 ≤ level → level < height.val → levelValid nodes seed secret layer tree level := by
    intro level hlevel hbelow
    exact hvalid level hlevel (by omega)
  step with parent_loop_spec address nodes seed secret layer tree height limit hmin hmax hlimit hframe hlower
    as ⟨nextAddress,nextNodes,hnextFrame,hnextValid⟩
  have hpaths :
      (if limit > 1#usize then do
        let shifted ← target >>> height
        let sibling ← lift (shifted ^^^ 1#u32)
        let siblingIndex ← lift (UScalar.cast .Usize sibling)
        let slot ← limit + siblingIndex
        let root ← Aeneas.Std.Array.index_usize nextNodes slot
        let level ← lift (UScalar.cast .Usize height)
        Aeneas.Std.Array.update path level root
      else ok path) ⦃ nextPath =>
        pathValid nextPath seed secret layer tree target.val (min (height.val+1) 8) ∧
        tailValid nextPath original ⦄ := by
    by_cases hsmall : height.val < 8
    · have hn : 0 < width (height.val+1) := by
        simp only [width,ite_eq_left (show height.val+1 ≤ 8 by omega)]
        exact Nat.pow_pos (by decide)
      have hs := width_succ height.val hsmall
      have hsplit : limit > 1#usize := by scalar_tac
      simp only [ite_eq_left hsplit]
      step as ⟨shifted,hshifted⟩
      step as ⟨sibling,hsibling⟩
      have hone : (1#u32).val = 1 := rfl
      have hsi : sibling.val = (target.val/2^height.val) ^^^ 1 := by
        rw [hsibling,UScalar.val_xor,hone,hshifted,Nat.shiftRight_eq_div_pow]
      have hbound := sibling_bound target.val height.val htarget hsmall
      have hb := width_bound height.val (by omega)
      step as ⟨siblingIndex,hsiblingIndex⟩
      have hi : siblingIndex.val = (target.val/2^height.val) ^^^ 1 := by scalar_tac
      step as ⟨slot,hslot⟩
      have hv : slot.val = width height.val+((target.val/2^height.val) ^^^ 1) := by scalar_tac
      step as ⟨root,hroot⟩
      have hr : root = nextNodes[width height.val+((target.val/2^height.val) ^^^ 1)]! := by
        rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nextNodes.val
          (width height.val+((target.val/2^height.val) ^^^ 1)) (by scalar_tac)]
        simpa only [hv] using hroot
      have hcanonical : nativeNode root = value seed secret layer tree height.val ((target.val/2^height.val) ^^^ 1) := by
        rw [hr]
        exact hnextValid height.val (by omega) (by omega) _ hbound
      step as ⟨level,hlevel⟩
      have hl : level.val = height.val := by scalar_tac
      step as ⟨nextPath,hnextPath⟩
      rw [hnextPath]
      refine ⟨?_,tail_update_valid path original root level (by omega) htail⟩
      have hp : pathValid path seed secret layer tree target.val height.val := by
        simpa only [Nat.min_eq_left hmax] using hpath
      have hu := path_update_valid path seed root secret layer tree target.val height.val level hsmall hl hp hcanonical
      simpa only [Nat.min_eq_left (show height.val+1 ≤ 8 by omega)] using hu
    · have he : height.val = 8 := by omega
      have hw : limit.val = 1 := by simpa only [he,width_eight] using hlimit
      have hstop : ¬limit > 1#usize := by scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok]
      exact ⟨by simpa [he] using hpath,htail⟩
  step with hpaths as ⟨nextPath,hnextPath,hnextTail⟩
  have hbits := System.Platform.le_numBits
  step as ⟨nextWidth,hshift⟩
  have hdiv : nextWidth.val = limit.val/2 := by
    norm_num [Nat.shiftRight_eq_div_pow] at hshift
    scalar_tac
  step as ⟨nextHeight,hnextHeight⟩
  refine ⟨hnextHeight,hnextFrame,hnextValid,hnextPath,hnextTail,?_⟩
  rw [hdiv,hlimit]
  exact width_shift height.val hmax

@[step] theorem levels_loop_spec (target : U32) (path original : Path) (address : Address) (nodes : Nodes)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer) (tree : Nat)
    (limit : Usize) (height : U32) (htarget : target.val < 256) (hheight : height.val = 5)
    (hlimit : limit.val = 8) (hframe : TreePrimitives.frame address seed layer tree)
    (hvalid : levelValid nodes seed secret layer tree 4)
    (hpath : pathValid path seed secret layer tree target.val 5) (htail : tailValid path original) :
    lean_sphincs.signing_tasks.xmss_finish_loop1 target path address nodes limit height ⦃ out =>
      validThrough out.2 seed secret layer tree 8 ∧
      pathValid out.1 seed secret layer tree target.val 8 ∧ tailValid out.1 original ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish_loop1
  apply loop.spec_decr_nat
    (fun state : Path × Address × Nodes × Usize × U32 => 9-state.2.2.2.2.val)
    (fun state => 5 ≤ state.2.2.2.2.val ∧ state.2.2.2.2.val ≤ 9 ∧
      state.2.2.2.1.val = width state.2.2.2.2.val ∧ TreePrimitives.frame state.2.1 seed layer tree ∧
      validThrough state.2.2.1 seed secret layer tree (state.2.2.2.2.val-1) ∧
      pathValid state.1 seed secret layer tree target.val (min state.2.2.2.2.val 8) ∧ tailValid state.1 original)
  · rintro ⟨currentPath,currentAddress,currentNodes,currentWidth,currentHeight⟩
      ⟨hmin,hmax,hwidth,hcurrentFrame,hcurrentValid,hcurrentPath,hcurrentTail⟩
    dsimp only at hmin hmax hwidth hcurrentFrame hcurrentValid hcurrentPath hcurrentTail
    dsimp only
    by_cases hrun : currentHeight.val ≤ 8
    · apply WP.spec_mono (levels_body_spec target currentPath original currentAddress currentNodes seed secret layer tree
        currentWidth currentHeight htarget hmin hrun hwidth hcurrentFrame hcurrentValid hcurrentPath hcurrentTail)
      intro result hresult
      cases result with
      | done v => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextPath,nextAddress,nextNodes,nextWidth,nextHeight⟩
        rcases hresult with ⟨hnext,hnextFrame,hnextValid,hnextPath,hnextTail,hnextWidth⟩
        dsimp only
        refine ⟨⟨by omega,by omega,?_,hnextFrame,?_,?_,hnextTail⟩,by omega⟩
        · simpa only [hnext] using hnextWidth
        · have he : nextHeight.val-1 = currentHeight.val := by omega
          simpa only [he] using hnextValid
        · simpa only [hnext] using hnextPath
    · have hc : currentHeight.val = 9 := by omega
      have hw : currentWidth.val = 0 := by simpa only [hc,width_nine] using hwidth
      have hstop : ¬currentWidth > 0#usize := by scalar_tac
      simp only [lean_sphincs.signing_tasks.xmss_finish_loop1.body,ite_eq_right hstop,WP.spec_ok]
      exact ⟨by simpa only [hc] using hcurrentValid,by simpa [hc] using hcurrentPath,hcurrentTail⟩
  · dsimp only
    refine ⟨by omega,by omega,?_,hframe,?_,?_,htail⟩
    · simpa only [hheight,width_five] using hlimit
    · intro level hlevel hbelow
      have he : level = 4 := by omega
      simpa only [he] using hvalid
    · simpa [hheight] using hpath

/-- The extracted merge preserves the selected low path and constructs the canonical upper path and root. -/
@[step] theorem xmss_finish_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer : EthLib.Cryptography.Sphincs.Layer)
    (tree : Nat) (roots : Roots) (target : U32) (path : Path)
    (hseed : publicKey.val.take 16 = seed.val) (htarget : target.val < 256)
    (hroots : ∀ j < 16, nativeNode (roots[j]!) = value seed secret layer tree 4 j)
    (hpath : pathValid path seed secret layer tree target.val 4) :
    lean_sphincs.signing_tasks.xmss_finish publicKey (stepWord layer.toNat) (treeWord tree) roots target path ⦃ out =>
      nativeNode out.1 = value seed secret layer tree 8 0 ∧
      pathValid out.2 seed secret layer tree target.val 8 ∧ tailValid out.2 path ⦄ := by
  unfold lean_sphincs.signing_tasks.xmss_finish
  step with ContextFrame.context_frame_spec publicKey seed hseed as ⟨address,hframe⟩
  step with ContextFrame.set_tree_frame_spec address seed .bottom layer 0 tree hframe as ⟨treeAddress,htreeFrame⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  let initial : Nodes := Aeneas.Std.Array.repeat 32#usize (Aeneas.Std.Array.repeat 16#usize 0#u8)
  step with copy_roots_spec roots initial seed secret layer tree hroots as ⟨nodes,hcopied⟩
  simp only [lean_sphincs.signing_tasks.SUBTREE_HEIGHT]
  step as ⟨shifted,hshifted⟩
  step as ⟨sibling,hsibling⟩
  have hone : (1#u32).val = 1 := rfl
  have hsi : sibling.val = (target.val/2^4) ^^^ 1 := by
    rw [hsibling,UScalar.val_xor,hone,hshifted,Nat.shiftRight_eq_div_pow]
  have hbound := sibling_bound target.val 4 htarget (by decide)
  simp only [width_four] at hbound
  step as ⟨siblingIndex,hsiblingIndex⟩
  have hi : siblingIndex.val = (target.val/2^4) ^^^ 1 := by scalar_tac
  step as ⟨root,hroot⟩
  have hr : root = roots[(target.val/2^4) ^^^ 1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos roots.val ((target.val/2^4) ^^^ 1) (by scalar_tac)]
    simpa only [hi] using hroot
  have hcanonical : nativeNode root = value seed secret layer tree 4 ((target.val/2^4) ^^^ 1) := by
    rw [hr]
    exact hroots _ hbound
  step as ⟨level,hlevel⟩
  have hl : level.val = 4 := by scalar_tac
  step as ⟨nextPath,hnextPath⟩
  have hnextValid : pathValid nextPath seed secret layer tree target.val 5 := by
    rw [hnextPath]
    exact path_update_valid path seed root secret layer tree target.val 4 level (by decide) hl hpath hcanonical
  have hnextTail : tailValid nextPath path := by
    rw [hnextPath]
    apply tail_update_valid path path root level (by omega)
    intro j _ _
    rfl
  simp only [lean_sphincs.signing_tasks.LOWER_SUBTREES]
  step as ⟨limit,hlimit⟩
  have hw : limit.val = 8 := by scalar_tac
  step as ⟨height,hheight⟩
  have hh : height.val = 5 := by scalar_tac
  step with levels_loop_spec target nextPath path treeAddress nodes seed secret layer tree limit height htarget hh hw
    htreeFrame hcopied hnextValid hnextTail as ⟨finalPath,finalNodes,hfinalNodes,hfinalPath,hfinalTail⟩
  step as ⟨result,hresult⟩
  have hr : result = finalNodes[1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos finalNodes.val 1 (by scalar_tac)]
    exact hresult
  refine ⟨?_,hfinalPath,hfinalTail⟩
  rw [hr]
  have hv := hfinalNodes 8 (by omega) (by omega) 0 (by simp only [width_eight]; omega)
  simpa only [width_eight,Nat.add_zero] using hv

end RustCrypto.ParallelXmss

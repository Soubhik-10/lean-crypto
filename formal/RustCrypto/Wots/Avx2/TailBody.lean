module
public import RustCrypto.Wots.Avx2.Group
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem single_hash_spec (address : Address) (node : Node) (selected : Usize) (step : U8)
    (seed : Node) (layer tree leaf : Nat)

    (hframe : chainFrame address seed layer tree leaf) :
    lean_sphincs.hash.HashContext.hash_node (groupAddress address selected step) node ⦃ out =>
      nativeNode out.1 = chainHash seed layer tree leaf selected.val step.val (nativeNode node) ∧
      chainFrame out.2 seed layer tree leaf ⦄ := by
  apply WP.spec_mono (RustCrypto.hash_node_spec (groupAddress address selected step) node)
  rintro ⟨root,next⟩ ⟨hr,hn⟩
  constructor
  · have eq : root = (nodeStep address (stepWord selected.val) step.val node).1 := by
      apply Aeneas.Std.Array.ext
      rw [hr,nodeStep,Aeneas.Std.Array.from_val]
      rfl
    rw [eq]
    exact node_step_hash seed layer tree leaf selected.val step.val address node hframe
  · change next.val.take 32 = _
    rw [hn]
    have hp := group_positioned_frame address selected step seed layer tree leaf hframe
    simpa [chainFrame, List.setSlice!, List.take_append, List.take_take, List.take_of_length_le] using hp

@[step] theorem tail_body_spec (address : Address) (nodes : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width) (count tail : Usize)
    (seed : Node) (layer tree leaf : Nat)
    (htail : tail.val < count.val) (hcount : count.val ≤ width.val)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36) (hframe : chainFrame address seed layer tree leaf) :
    lean_sphincs.wots.recover_window_loop0_loop1.body chains steps count address nodes tail ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextTail) => nextTail.val = tail.val+1 ∧
          chainFrame nextAddress seed layer tree leaf ∧
          ∃ root : Node, nextNodes = nodes.set (chains[tail.val]!) root ∧
            nativeNode root = chainHash seed layer tree leaf (chains[tail.val]!).val (steps[tail.val]!).val
              (nativeNode (nodes[(chains[tail.val]!).val]!)) ⦄ := by
  unfold lean_sphincs.wots.recover_window_loop0_loop1.body
  have hrun : tail < count := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨selected,hselected⟩
  have hs : selected = chains[tail.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos chains.val tail.val (by scalar_tac)]
    exact hselected
  have hbound : selected.val < 36 := by rw [hs]; exact hchains tail.val (by omega)
  step as ⟨chainWord,hchainWord⟩
  step as ⟨step,hvstep⟩
  have hs' : step = steps[tail.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos steps.val tail.val (by scalar_tac)]
    exact hvstep
  step with widen_step_spec step as ⟨stepWordValue,hstepWord⟩
  step with RustCrypto.set_position_spec address chainWord stepWordValue as ⟨updated,hupdated⟩
  have hchainEq : chainWord = stepWord selected.val := by
    apply UScalar.eq_of_val_eq
    change chainWord.val = selected.val % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  have hstepEq : stepWordValue = stepWord step.val := by
    apply UScalar.eq_of_val_eq
    change stepWordValue.val = step.val%4294967296
    rw [Nat.mod_eq_of_lt (by scalar_tac)]
    exact hstepWord
  have hu : updated = groupAddress address selected step := by
    apply Aeneas.Std.Array.ext
    simpa only [groupAddress,positioned,Aeneas.Std.Array.from_val,hchainEq,hstepEq] using hupdated
  rw [hu]
  step as ⟨value,hvalue⟩
  have hv : value = nodes[selected.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val selected.val (by scalar_tac)]
    exact hvalue
  rw [hv]
  step with single_hash_spec address (nodes[selected.val]!) selected step seed layer tree leaf hframe
    as ⟨root,nextAddress,hroot,hnextFrame⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextTail,hnextTail⟩
  refine ⟨hnextTail,hnextFrame,root,?_,?_⟩
  · simpa only [hs] using hnextNodes
  · simpa only [hs,hs'] using hroot

end RustCrypto.WotsAvx2

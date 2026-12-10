module
public import RustCrypto.Wots.Avx2.Positions
public import RustCrypto.Wots.Avx2.Gather
public import RustCrypto.Wots.Avx2.Scatter
public import RustCrypto.Wots.Avx2.Step
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.BatchNodes (width)
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem group_positioned_frame (a : Address) (selected : Usize) (step : U8) (seed : Node)
    (layer tree leaf : Nat) (hf : chainFrame a seed layer tree leaf) :
    chainFrame (groupAddress a selected step) seed layer tree leaf := by
  simpa [chainFrame,groupAddress,positioned,List.take_append,List.take_of_length_le] using hf

@[step] theorem recover_group_spec (addresses : Aeneas.Std.Array Address width)
    (nodes : Aeneas.Std.Array Node 36#usize) (chains : Aeneas.Std.Array Usize width) (steps : Aeneas.Std.Array U8 width)
    (seed : Node) (layer tree leaf : Nat)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36)
    (hframes : ∀ j < width.val, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_group addresses nodes chains steps ⦃ out =>
      ∃ values : Aeneas.Std.Array Node width,
        out.2 = scatter chains values width.val 0 nodes ∧
        (∀ j < width.val, nativeNode (values[j]!) = chainHash seed layer tree leaf (chains[j]!).val (steps[j]!).val
          (nativeNode (nodes[(chains[j]!).val]!))) ∧
        (∀ j < width.val, chainFrame (out.1[j]!) seed layer tree leaf) ⦄ := by
  unfold lean_sphincs.wots.recover_group
  step with position_group_spec addresses chains steps hchains as ⟨positioned,hpositioned⟩
  step with gather_array_spec nodes chains hchains as ⟨gathered,hgathered⟩
  step with RustCrypto.BatchNodes.hash_nodes_spec positioned gathered as ⟨values,nextAddresses,hvalues,hnextAddresses⟩
  step with scatter_loop_spec nodes chains values 0#usize (by decide) hchains as ⟨nextNodes,hscatter⟩
  refine ⟨values,hscatter,?_,?_⟩
  · intro j hj
    have hn : values[j]! = (nodeStep (addresses[j]!) (stepWord (chains[j]!).val)
        (steps[j]!).val (nodes[(chains[j]!).val]!)).1 := by
      apply Aeneas.Std.Array.ext
      rw [hvalues j hj,hpositioned j hj,hgathered j hj,nodeStep,Aeneas.Std.Array.from_val]
      rfl
    rw [hn]
    exact node_step_hash seed layer tree leaf (chains[j]!).val (steps[j]!).val (addresses[j]!)
      (nodes[(chains[j]!).val]!) (hframes j hj)
  · intro j hj
    have hf := group_positioned_frame (addresses[j]!) (chains[j]!) (steps[j]!) seed layer tree leaf (hframes j hj)
    rw [← hpositioned j hj] at hf
    change (nextAddresses[j]!).val.take 32 = _
    rw [hnextAddresses j hj]
    simpa [chainFrame, List.setSlice!, List.take_take, List.take_append, List.take_of_length_le] using hf

end RustCrypto.WotsAvx2

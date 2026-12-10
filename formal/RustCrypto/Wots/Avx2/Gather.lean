module
public import RustCrypto.Wots.Chain
public import RustCrypto.Hash.Batch.Nodes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

@[step] theorem gather_closure_spec (nodes : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (lane : Usize) (hlane : lane.val < width.val)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36) :
    lean_sphincs.wots.recover_group.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes18.call_mut (nodes,chains) lane
      ⦃ out => out.1 = nodes[(chains[lane.val]!).val]! ∧ out.2 = (nodes,chains) ⦄ := by
  unfold lean_sphincs.wots.recover_group.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes18.call_mut
  step as ⟨selected,hselected⟩
  have hs : selected = chains[lane.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos chains.val lane.val (by scalar_tac)]
    exact hselected
  have hb : selected.val < 36 := by rw [hs]; exact hchains lane.val hlane
  step as ⟨value,hvalue⟩
  refine ⟨?_,rfl⟩
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (chains[lane.val]!).val (by scalar_tac)]
  simpa only [hs] using hvalue

@[step] theorem gather_array_spec (nodes : Aeneas.Std.Array Node 36#usize)
    (chains : Aeneas.Std.Array Usize width) (hchains : ∀ j < width.val, (chains[j]!).val < 36) :
    core.array.from_fn width
      lean_sphincs.wots.recover_group.closure.Insts.CoreOpsFunctionFnMutTupleUsizeFixedBytes18 (nodes,chains)
      ⦃ out => ∀ j < width.val, out[j]! = nodes[(chains[j]!).val]! ⦄ := by
  apply core.array.from_fn.spec_stateless_getElem! _ _ _ (fun j (value : Node) => value = nodes[(chains[j]!).val]!)
  intro lane hlane
  exact gather_closure_spec nodes chains lane hlane hchains

end RustCrypto.WotsAvx2

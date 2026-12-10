module
public import RustCrypto.Wots.Recovery.Layout
public import RustCrypto.Wots.Avx2.Window
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 300000

@[step] theorem clone_closure_spec (address : Address) (lane : Usize) :
    lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut address lane
      ⦃ out => out.1 = address ∧ out.2 = address ⦄ := by
  unfold lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut
  unfold lean_sphincs.hash.HashContext.Insts.CoreCloneClone.clone
  step*

@[step] theorem clone_array_spec (address : Address) :
    core.array.from_fn width
      lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext address
      ⦃ out => ∀ j < width.val, out[j]! = address ⦄ := by
  apply core.array.from_fn.spec_stateless_getElem! _ _ _ (fun _ (value : Address) => value = address)
  intro lane hlane
  exact clone_closure_spec address lane

theorem endpoint_bytes (vs : Aeneas.Std.Array Node 36#usize) (ends : Fin 36 → Sphincs.Bytes)
    (hv : ∀ i : Fin 36, nativeNode (vs[i.val]!) = ends i) :
    (vs.val.flatMap (fun x => x.val)).map (fun b => UInt8.ofBitVec b.bv) = (List.ofFn ends).flatten := by
  have hl : vs.val.map nativeNode = List.ofFn ends := by
    apply List.ext_getElem
    · simp [vs.property]
    · intro i h _
      have hi : i < 36 := by simpa only [List.length_map,vs.property,show (36#usize).val = 36 from rfl] using h
      have he := hv ⟨i,hi⟩
      rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos vs.val i (by scalar_tac)] at he
      simpa only [List.getElem_map,List.getElem_ofFn] using he
  rw [←hl,←List.flatMap_def,List.map_flatMap]
  rfl

end RustCrypto.WotsAvx2

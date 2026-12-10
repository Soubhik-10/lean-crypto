module
public import RustCrypto.Wots.Recovery.Layout
public import RustCrypto.Wots.Avx2.Window
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 300000

@[step] theorem clone_closure_spec (address : Address) (lane : Usize) :
    lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut address lane
      ⦃ out => out.1 = address ∧ out.2 = address ⦄ := by
  unfold lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut
  unfold lean_sphincs.hash.HashContext.Insts.CoreCloneClone.clone
  step*

@[step] theorem clone_array_spec (address : Address) :
    core.array.from_fn 4#usize
      lean_sphincs.wots.recover_chains.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext address
      ⦃ out => ∀ j < 4, out[j]! = address ⦄ := by
  apply core.array.from_fn.spec_stateless_getElem! _ _ _ (fun _ (value : Address) => value = address)
  intro lane hlane
  exact clone_closure_spec address lane

/-- Append exactly the live part of a window to the canonical endpoint prefix. -/
@[step] theorem append_window_spec (reader : Slice U8) (ends : List U8) (width : Usize)
    (nodes : Aeneas.Std.Array Node 16#usize) (start : Nat) (initial : List UInt8)
    (roots : Sphincs.ChainIndex → Sphincs.Digest) (hw : width.val ≤ 16) (hb : start+width.val ≤ 72)
    (he : ends.map (fun b => UInt8.ofBitVec b.bv) = initial ++ WotsRecover.endsBefore roots start)
    (hv : ∀ (j : Nat) (hj : j < width.val), nativeNode (nodes[j]!) = roots ⟨start+j, by change start+j < 72; omega⟩) :
    lean_sphincs.wots.recover_chains_loop0_loop0 reader ends width nodes 0#usize ⦃ out =>
      out.1 = reader ∧ out.2.map (fun b => UInt8.ofBitVec b.bv) =
        initial ++ WotsRecover.endsBefore roots (start+width.val) ⦄ := by
  unfold lean_sphincs.wots.recover_chains_loop0_loop0
  apply loop.spec_decr_nat
    (fun s : Slice U8 × List U8 × Usize => width.val-s.2.2.val)
    (fun s => s.1 = reader ∧ s.2.2.val ≤ width.val ∧ s.2.1.map (fun b => UInt8.ofBitVec b.bv) =
      initial ++ WotsRecover.endsBefore roots (start+s.2.2.val))
  · rintro ⟨r,e,i⟩ ⟨hr,hi,hends⟩
    dsimp only at hr hi hends
    unfold lean_sphincs.wots.recover_chains_loop0_loop0.body
    by_cases hrun : i.val < width.val
    · have hh : i < width := by scalar_tac
      simp only [ite_eq_left hh]
      step as ⟨node,hn⟩
      simp only [alloy_primitives.utils.Keccak256.update,
        alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref, Aeneas.Std.Array.to_slice]
      step as ⟨j,hj⟩
      have hnode : node = nodes[i.val]! := by
        rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ i.val (by scalar_tac)]
        exact hn
      have hi' : j.val = i.val+1 := hj
      let ix : Sphincs.ChainIndex := ⟨start+i.val,by change start+i.val < 72; omega⟩
      have hsucc := WotsRecover.ends_before_succ roots ix
      have hnodeBytes : node.val.map (fun b => UInt8.ofBitVec b.bv) = HashSig.littleEndianBytes 18 (roots ix) := by
        rw [← hv i.val hrun, ← hnode]
        exact (RustCrypto.AddressBridge.asBits_bytes node).symm
      refine ⟨hr, by omega, ?_, by omega⟩
      simp only [Slice.from_val, List.map_append, hends, hnodeBytes, hi', ← Nat.add_assoc]
      change _ = initial ++ WotsRecover.endsBefore roots (ix.val+1)
      rw [hsucc, List.append_assoc]
    · have hh : ¬i < width := by scalar_tac
      have hfinish : i.val = width.val := by omega
      simp only [ite_eq_right hh, WP.spec_ok]
      exact ⟨hr, by simpa only [hfinish] using hends⟩
  · exact ⟨rfl, by simp, by simpa using he⟩

end RustCrypto.WotsAvx2

module
public import RustCrypto.Wots.Backend
public import RustCrypto.Wots.Avx2.Prefix
public import RustCrypto.Wots.Avx2.ReadFull
public import RustCrypto.Hash.Batch.AppendNodes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge RustCrypto.WotsAvx2

/-- The native SIMD entry processes one 36-node window; a short read consumes only complete nodes. -/
theorem simd_backend_contract : ChainsContract := by
  intro address reader ends digits word seed layer tree leaf hd hf
  unfold lean_sphincs.wots.recover_chains
  step with clone_array_spec address as ⟨aa,hclones⟩
  step with read_window_total_spec reader as ⟨found,r,hr,hfound⟩
  cases he : found with
  | none =>
    rw [he] at hfound
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,WP.spec_ok]
    have hshort : ¬648 ≤ reader.val.length := by omega
    simp [hshort,hr]
  | some vs =>
    rw [he] at hfound
    obtain ⟨room,input⟩ := hfound
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok]
    have ha (j : Nat) (hj : j < BatchNodes.width.val) : chainFrame (aa[j]!) seed layer tree leaf := by
      rw [hclones j hj]
      exact hf
    step with recover_window_statement_spec address aa digits vs word seed layer tree leaf hd hf ha
      as ⟨values,addr,contexts,frame,hvalues⟩
    step with AppendNodes.append_nodes_spec values ends as ⟨bytes,hbytes⟩
    refine ⟨by simp [room],frame.trans hf.symm,hr,?_⟩
    intro _
    rw [hbytes,List.map_append]
    congr 1
    apply endpoint_bytes
    intro i
    rw [hvalues i]
    simp only [endVector,nativeNode,AddressBridge.native_list,input i.val i.isLt]

end RustCrypto.WotsRecover

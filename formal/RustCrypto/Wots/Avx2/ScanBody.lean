module
public import RustCrypto.Wots.Avx2.Group
public import RustCrypto.Wots.Avx2.Queue
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 500000

/-- A scan iteration either leaves the queue alone, appends (chain,step), or hashes the filled group. -/
@[step] theorem scan_body_spec (addresses : Aeneas.Std.Array Address width) (nodes : Aeneas.Std.Array Node 36#usize)
    (digits : WotsRecover.Digits) (step : U8) (chains : Aeneas.Std.Array Usize width)
    (steps : Aeneas.Std.Array U8 width) (carry : Bool) (count chain : Usize)
    (seed : Node) (layer tree leaf : Nat) (hi : chain.val < 36) (hc : count.val < width.val)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36)
    (hframes : ∀ j < width.val, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_window_loop0_loop0.body digits step addresses nodes chains steps carry count chain ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddresses,nextNodes,nextChains,nextSteps,nextCarry,nextCount,nextChain) =>
          nextChain.val = chain.val+1 ∧ (∀ j < width.val, chainFrame (nextAddresses[j]!) seed layer tree leaf) ∧
          (if (digits[chain.val]!).val ≤ step.val then nextChains = chains.set count chain ∧ nextSteps = steps.set count step ∧
            (if count.val+1 = width.val then nextCount.val = 0 ∧ nextCarry = true ∧
              ∃ values : Aeneas.Std.Array Node width, nextNodes = scatter nextChains values width.val 0 nodes ∧
                ∀ j < width.val, nativeNode (values[j]!) = chainHash seed layer tree leaf (nextChains[j]!).val
                  (nextSteps[j]!).val (nativeNode (nodes[(nextChains[j]!).val]!))
             else nextCount.val = count.val+1 ∧ nextCarry = carry ∧ nextNodes = nodes)
           else nextChains = chains ∧ nextSteps = steps ∧ nextCarry = carry ∧ nextCount = count ∧ nextNodes = nodes) ⦄ := by
  unfold lean_sphincs.wots.recover_window_loop0_loop0.body
  have hrun : chain < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨digit,hdigit⟩
  have hd : digit = digits[chain.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos digits.val chain.val (by scalar_tac)]
    exact hdigit
  by_cases active : (digits[chain.val]!).val ≤ step.val
  · have ht : digit <= step := by rw [hd]; exact active
    simp only [ite_eq_left ht]
    step as ⟨borrow,hborrow,hrestore⟩
    rcases borrow with ⟨_,restore⟩
    dsimp only at hborrow hrestore ⊢
    step as ⟨borrow',hborrow',hrestore'⟩
    rcases borrow' with ⟨_,restore'⟩
    dsimp only at hborrow' hrestore' ⊢
    simp only [hrestore,hrestore']
    step as ⟨n,hn⟩
    have hnew := append_bounded chains count chain hc hi hchains
    by_cases flush : count.val+1 = width.val
    · have heq : n = lean_sphincs.hash.batch.WIDTH := by
        apply UScalar.eq_of_val_eq
        simp only [lean_sphincs.hash.batch.WIDTH]
        scalar_tac
      simp only [ite_eq_left heq,ite_eq_left active,ite_eq_left flush]
      step with recover_group_spec addresses nodes (chains.set count chain) (steps.set count step)
        seed layer tree leaf hnew hframes as ⟨p,values,hsc,hv,hf⟩
      rcases p with ⟨a,v⟩
      dsimp only at hsc hv hf ⊢
      step as ⟨next,hnxt⟩
      exact ⟨hnxt,hf,rfl,values,hsc,hv⟩
    · have hne : n ≠ lean_sphincs.hash.batch.WIDTH := by
        intro eq
        have he := congrArg UScalar.val eq
        simp only [lean_sphincs.hash.batch.WIDTH] at he
        scalar_tac
      simp only [ite_eq_right hne,ite_eq_left active,ite_eq_right flush]
      step*
  · have ht : ¬digit <= step := by rw [hd]; exact active
    simp only [ite_eq_right ht,ite_eq_right active]
    step*

end RustCrypto.WotsAvx2

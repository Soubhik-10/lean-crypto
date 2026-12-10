module
public import RustCrypto.Wots.Batch.PublicLeafLanes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsBatchLeaf
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge
open RustCrypto.BatchNodes (width)

def walked (seed : Node) (layer tree leaf base : Nat) (starts : Nat → Sphincs.Bytes) (j step : Nat) :=
  Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf (base+j) (starts j) 0 step

private theorem walked_succ (seed : Node) (layer tree leaf base : Nat) (starts : Nat → Sphincs.Bytes) (j step : Nat) :
    walked seed layer tree leaf base starts j (step+1) =
      Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (Sphincs.address layer tree Sphincs.AddressType.chain leaf (base+j) step)
        (walked seed layer tree leaf base starts j step) := by
  simp only [walked,Sphincs.chain,Nat.sub_zero,List.range'_concat,List.foldlM_append,
    Nat.zero_add,Nat.one_mul,List.foldlM_cons,List.foldlM_nil,Bind.bind,Pure.pure]

private theorem round_body (seed : Node) (layer tree leaf : Nat) (starts : Nat → Sphincs.Bytes)
    (chain : Usize) (step : U8) (addrs : Addresses) (values : Values)
    (hc : chain.val < 36) (hs : step.val < 15)
    (ha : ∀ j < width.val, (addrs[j]!).val.take 32 = chainHead seed layer tree leaf)
    (hv : ∀ j < width.val, nativeNode (values[j]!) = walked seed layer tree leaf chain.val starts j step.val) :
    lean_sphincs.wots.public_leaf_loop0_loop1.body chain addrs values step ⦃ out =>
      match out with
      | .done _ => False
      | .cont (contexts,vs,k) => k.val = step.val+1 ∧
          (∀ j < width.val, (contexts[j]!).val.take 32 = chainHead seed layer tree leaf) ∧
          ∀ j < width.val, nativeNode (vs[j]!) = walked seed layer tree leaf chain.val starts j k.val ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop1.body
  have hb : step < lean_sphincs.params.CHAIN_END := by simp only [lean_sphincs.params.CHAIN_END]; scalar_tac
  simp only [ite_eq_left hb]
  step with position_lanes addrs chain step hc as ⟨pos,hpos⟩
  step with BatchNodes.hash_nodes_spec pos values as ⟨vs,contexts,hv',ha'⟩
  step as ⟨k,hk⟩
  refine ⟨hk,?_,?_⟩
  · intro j hj
    rw [ha' j hj,hpos j hj]
    simpa [positioned,List.setSlice!,List.take_append,List.take_of_length_le] using ha j hj
  · intro j hj
    have hash := node_step_hash seed layer tree leaf (chain.val+j) step.val (addrs[j]!) (values[j]!) (ha j hj)
    have hnode : vs[j]! = (nodeStep (addrs[j]!) (stepWord (chain.val+j)) step.val (values[j]!)).1 := by
      apply Aeneas.Std.Array.ext
      rw [hv' j hj,hpos j hj,nodeStep,Aeneas.Std.Array.from_val]
    rw [hnode,hash,hv j hj,hk,walked_succ]

@[step] theorem rounds (seed : Node) (layer tree leaf : Nat) (starts : Nat → Sphincs.Bytes)
    (chain : Usize) (addrs : Addresses) (values : Values) (hc : chain.val < 36)
    (ha : ∀ j < width.val, (addrs[j]!).val.take 32 = chainHead seed layer tree leaf)
    (hv : ∀ j < width.val, nativeNode (values[j]!) = starts j) :
    lean_sphincs.wots.public_leaf_loop0_loop1 addrs chain values 0#u8 ⦃ out =>
      (∀ j < width.val, (out.1[j]!).val.take 32 = chainHead seed layer tree leaf) ∧
      ∀ j < width.val, nativeNode (out.2[j]!) = walked seed layer tree leaf chain.val starts j 15 ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop1
  apply loop.spec_decr_nat (fun s : Addresses × Values × U8 => 15-s.2.2.val)
    (fun s => s.2.2.val ≤ 15 ∧ (∀ j < width.val, (s.1[j]!).val.take 32 = chainHead seed layer tree leaf) ∧
      ∀ j < width.val, nativeNode (s.2.1[j]!) = walked seed layer tree leaf chain.val starts j s.2.2.val)
  · rintro ⟨contexts,vs,k⟩ ⟨hk,haa,hvv⟩
    dsimp only at hk haa hvv
    by_cases h : k.val < 15
    · apply WP.spec_mono (round_body seed layer tree leaf starts chain k contexts vs hc h haa hvv)
      rintro (⟨a,v,step⟩ | _) hbody
      swap
      · exact False.elim hbody
      · obtain ⟨hn,ha',hv'⟩ := hbody
        dsimp only
        exact ⟨⟨by omega,ha',hv'⟩,by omega⟩
    · have he : k.val = 15 := by omega
      have hstop : ¬ k < lean_sphincs.params.CHAIN_END := by simp only [lean_sphincs.params.CHAIN_END]; scalar_tac
      simpa only [lean_sphincs.wots.public_leaf_loop0_loop1.body,ite_eq_right hstop,WP.spec_ok,←he] using And.intro haa hvv
  · exact ⟨Nat.zero_le _,ha,hv⟩

end RustCrypto.WotsBatchLeaf

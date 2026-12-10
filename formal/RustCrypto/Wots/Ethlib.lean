module
public import RustCrypto.Wots.ChainOrder
public import RustCrypto.Hash.DomainFrame
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
set_option maxHeartbeats 300000

def chainHead (seed : Node) (layer tree leaf : Nat) :=
  (typedKeyHead seed layer tree leaf Sphincs.AddressType.chain 0 0).take 32

private theorem positioned_head (seed : Node) (layer tree leaf : Nat)
    (address : Address) (chain step : Nat) (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    (positioned address (stepWord chain) (stepWord step)).val.take 40 =
      typedKeyHead seed layer tree leaf Sphincs.AddressType.chain chain step := by
  simp [positioned, hhead, chainHead, typedKeyHead, headBytes, List.take_append, List.append_assoc,
    List.take_of_length_le]

theorem node_step_hash (seed : Node) (layer tree leaf chain step : Nat) (adr : Address) (node : Node)
    (hh : adr.val.take 32 = chainHead seed layer tree leaf) :
    nativeNode (nodeStep adr (stepWord chain) step node).1 =
      Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (Sphincs.address layer tree Sphincs.AddressType.chain leaf chain step) (nativeNode node) := by
  rw [nativeNode, native_list, nodeStep, Aeneas.Std.Array.from_val]
  rw [truncated_digest,List.map_append,positioned_head seed layer tree leaf adr chain step hh,key_head_native]
  rfl

private theorem node_step_frame (a : Address) (node : Node) (chain : U32) (step : Nat) :
    (nodeStep a chain step node).2.val.take 32 = a.val.take 32 := by
  simp [nodeStep, List.setSlice!, positioned, List.take_append, List.take_of_length_le]

theorem walk_statement (seed : Node) (layer tree leaf chain : Nat)
    (address : Address) (node : Node) (start fuel : Nat)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    let out := walk fuel start (stepWord chain) address node
    nativeNode out.1 = Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
      layer tree leaf chain (nativeNode node) start (start+fuel) ∧
      out.2.val.take 32 = address.val.take 32 := by
  simp only [Sphincs.chain,Nat.add_sub_cancel_left]
  induction fuel with
  | zero => simp [walk]
  | succ n ih =>
    obtain ⟨hv,hf⟩ := ih
    rw [walk_snoc,List.range'_concat,List.foldlM_append]
    simp only [Nat.one_mul,List.foldlM_cons,List.foldlM_nil,Bind.bind,Pure.pure]
    let prev := walk n start (stepWord chain) address node
    constructor
    · rw [node_step_hash seed layer tree leaf chain (start+n) prev.2 prev.1 (hf.trans hhead), hv]
    · exact (node_step_frame prev.2 prev.1 (stepWord chain) (start+n)).trans hf

end RustCrypto.WotsEthlib

module
public import RustCrypto.Wots.ChainOrder
public import RustCrypto.Hash.DomainFrame
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge
open Sphincs (Layer TreeIndex TreeLeafIndex ChainIndex addressedHashInput)
open Sphincs.Verification
set_option maxHeartbeats 300000

def chainHead (seed : Node) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) :=
  (typedKeyHead seed layer tree leaf .wotsHash 0 0).take 32

private theorem positioned_head (seed : Node) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (address : Address) (chain step : Nat) (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    (positioned address (stepWord chain) (stepWord step)).val.take 40 =
      typedKeyHead seed layer tree leaf .wotsHash chain step := by
  simp [positioned, hhead, chainHead, typedKeyHead, headBytes, List.take_append, List.append_assoc,
    List.take_of_length_le]

private theorem node_step_hash (seed : Node) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (chain : ChainIndex) (step : HashSig.ChainStep) (adr : Address) (node : Node)
    (hh : adr.val.take 32 = chainHead seed layer tree leaf) :
    asBits (nodeStep adr (stepWord chain.val) step.val node).1 =
      tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
        (.chain layer tree leaf chain step) (HashSig.littleEndianBytes 18 (asBits node)) := by
  let cur := positioned adr (stepWord chain.val) (stepWord step.val)
  have hhead := positioned_head seed layer tree leaf adr chain.val step.val hh
  change cur.val.take 40 = _ at hhead
  have hprefix : (cur.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 (asBits seed) ++ (Sphincs.keyAddress .wotsHash layer tree leaf chain.val step.val).toBytes := by
    have hb : HashSig.littleEndianBytes 18 (asBits seed) = (native seed).toList := asBits_bytes seed
    rw [hhead, key_head_native, hb]
  obtain ⟨out, ⟨hout, _⟩, hcanonical, _⟩ := WP.spec_exists (WP.spec_and
    (RustCrypto.hash_node_spec cur node) (RustCrypto.TweakableBridge.hash_node_statement_spec cur node
      (asBits seed) (Sphincs.keyAddress .wotsHash layer tree leaf chain.val step.val) hprefix))
  have heq : out.1 = (nodeStep adr (stepWord chain.val) step.val node).1 := by
    apply Aeneas.Std.Array.ext
    exact hout
  rw [← heq]
  exact hcanonical

private theorem node_step_frame (a : Address) (node : Node) (chain : U32) (step : Nat) :
    (nodeStep a chain step node).2.val.take 32 = a.val.take 32 := by
  simp [nodeStep, List.setSlice!, positioned, List.take_append, List.take_of_length_le]


theorem walk_statement
    (seed : Node) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (chain : ChainIndex)
    (address : Address) (node : Node) (start fuel : Nat) (hbound : start+fuel ≤ 3)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    let out := walk fuel start (stepWord chain.val) address node
    asBits out.1 = chainWalk (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf chain
      start fuel (asBits node) ∧ out.2.val.take 32 = address.val.take 32 := by
  induction fuel with
  | zero => simp [walk, chainWalk, Sphincs.walkChain, Pure.pure]
  | succ n ih =>
    obtain ⟨hv, hf⟩ := ih (by omega)
    rw [walk_snoc]
    let prev := walk n start (stepWord chain.val) address node
    change asBits prev.1 = _ at hv
    change prev.2.val.take 32 = _ at hf
    have hstart : start+n < 3 := by omega
    constructor
    · have hs := node_step_hash seed layer tree leaf chain ⟨start+n,hstart⟩ prev.2 prev.1 (hf.trans hhead)
      rw [hs]
      rw [hv]
      change _ = Sphincs.walkChain _ start (n+1) _
      simp only [Sphincs.walkChain, Bind.bind, show start+n < HashSig.chainLength-1 from hstart, _root_.dite_true]
      rfl
    · exact (node_step_frame prev.2 prev.1 (stepWord chain.val) (start+n)).trans hf

end RustCrypto.WotsEthlib

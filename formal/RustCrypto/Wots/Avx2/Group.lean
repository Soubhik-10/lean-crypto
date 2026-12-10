module
public import RustCrypto.Wots.Avx2.Positions
public import RustCrypto.Wots.Avx2.Gather
public import RustCrypto.Wots.Avx2.Scatter
public import RustCrypto.Wots.Avx2.Step
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem group_positioned_head (a : Address) (selected offset : Usize) (step : U8) (seed : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hf : chainFrame a seed layer tree leaf) :
    (groupAddress a selected offset step).val.take 40 =
      typedKeyHead seed layer tree leaf .wotsHash (offset.val+selected.val) step.val := by
  change a.val.take 32 = _ at hf
  simp [groupAddress, positioned, hf, chainHead, typedKeyHead, headBytes, List.take_append, List.append_assoc,
    List.take_of_length_le]

theorem group_positioned_frame (a : Address) (selected offset : Usize) (step : U8) (seed : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hf : chainFrame a seed layer tree leaf) :
    chainFrame (groupAddress a selected offset step) seed layer tree leaf := by
  simpa [chainFrame, groupAddress, positioned, List.take_append, List.take_of_length_le] using hf

theorem group_value (input : List U8) (value node seed : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (chain step : Nat) (hv : node.val = (RustCrypto.digest (input ++ value.val)).val.take 18)
    (hhead : input = typedKeyHead seed layer tree leaf .wotsHash chain step) :
    nativeNode node = chainHash seed layer tree leaf chain step (nativeNode value) := by
  have hs : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
  have hvalue : HashSig.littleEndianBytes 18 (nativeNode value) = (native value).toList := asBits_bytes value
  change HashSig.ofLittleEndianBytes 18 (native node).toList = _
  rw [native_list, hv, truncated_digest, List.map_append, hhead, key_head_native]
  unfold chainHash
  change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600
    (Sphincs.addressedHashInput (nativeNode seed) _ (HashSig.littleEndianBytes 18 (nativeNode value))))
  rw [Sphincs.addressedHashInput, hs, hvalue, native_list value]

@[step] theorem recover_group_spec (addresses : Aeneas.Std.Array Address 4#usize)
    (nodes : Aeneas.Std.Array Node 16#usize) (chains : Aeneas.Std.Array Usize 4#usize) (offset : Usize) (step : U8)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hchains : ∀ j < 4, (chains[j]!).val < 16) (hoffset : offset.val < 72)
    (hframes : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_group addresses nodes chains offset step ⦃ out =>
      ∃ values : Aeneas.Std.Array Node 4#usize,
        out.2 = scatter chains values 4 0 nodes ∧
        (∀ j < 4, nativeNode (values[j]!) = chainHash seed layer tree leaf (offset.val+(chains[j]!).val) step.val
          (nativeNode (nodes[(chains[j]!).val]!))) ∧
        (∀ j < 4, chainFrame (out.1[j]!) seed layer tree leaf) ⦄ := by
  unfold lean_sphincs.wots.recover_group
  step with position_group_spec addresses chains offset step hchains hoffset as ⟨positioned,hpositioned⟩
  step with gather_array_spec nodes chains hchains as ⟨gathered,hgathered⟩
  step with RustCrypto.BatchNodes.hash_nodes_spec positioned gathered as ⟨values,nextAddresses,hvalues,hnextAddresses⟩
  step with scatter_loop_spec nodes chains values 0#usize (by decide) hchains as ⟨nextNodes,hscatter⟩
  refine ⟨values,hscatter,?_,?_⟩
  · intro j hj
    rw [← hgathered j hj]
    apply group_value ((positioned[j]!).val.take 40)
    · exact hvalues j hj
    · rw [hpositioned j hj]
      exact group_positioned_head _ _ _ _ seed layer tree leaf (hframes j hj)
  · intro j hj
    have hf := group_positioned_frame (addresses[j]!) (chains[j]!) offset step seed layer tree leaf (hframes j hj)
    rw [← hpositioned j hj] at hf
    change (nextAddresses[j]!).val.take 32 = _
    rw [hnextAddresses j hj]
    simpa [chainFrame, List.setSlice!, List.take_take, List.take_append, List.take_of_length_le] using hf

end RustCrypto.WotsAvx2

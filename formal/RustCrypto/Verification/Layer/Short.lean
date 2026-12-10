module
public import RustCrypto.Verification.Layer.Model
public import RustCrypto.Tree.ClimbShort
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib

/-- Missing WOTS bytes and incomplete authentication paths both reject the layer. -/
@[step] theorem recover_layer_short_with_backend (backend : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Sphincs.Layer) (index : Sphincs.Index)
    (hindex : sourceIndex.val = index.val / 2^(Sphincs.bitsBelowLayer layer))
    (hshort : reader.val.length < 1300+18*Sphincs.layerHeight layer) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1 = none ∧ out.2.1.val.take 27 = treePrefix seed layer (Sphincs.treeOfIndex layer index) ∧
      out.2.2.2.val = (Sphincs.treeOfIndex layer index).val ⦄ := by
  let tree := Sphincs.treeOfIndex layer index
  let leaf := Sphincs.leafOfIndex layer index
  unfold lean_sphincs.verifier.recover_layer
  step with take_layer_typed_spec sourceIndex layer index hindex as ⟨sourceLeaf,nextIndex,hl,ht,hnext⟩
  rw [hl,ht]
  step with ContextFrame.set_tree_frame_spec address seed layer tree hseed as ⟨layerAddress,hframe⟩
  step with WotsRecover.entry_with_backend backend layerAddress reader node seed layer tree leaf hframe
    as ⟨wots,after,remaining,hwots,hafter,hremaining⟩
  have hprefix := hafter.trans hframe
  have hidx : (⟨BitVec.ofNat 64 tree.val⟩ : U64).val = tree.val := ht ▸ hnext
  cases wots with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact ⟨True.intro,hprefix,hidx⟩
  | some value =>
    have hroom : 1300 ≤ reader.val.length := by
      by_contra h
      simp only [WotsRecover.expectedLeaf, ite_eq_right h, Option.map_some] at hwots
      contradiction
    rw [consumed_success reader.val seed node layer tree leaf value hroom hwots.symm] at hremaining
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lean_sphincs.verifier.HYPERTREE]
    step with WotsSource.domain_spec as ⟨dom,hd⟩
    have hf : TreePrimitives.frame dom seed layer tree := hd ▸ TreePrimitives.domain_tree_frame after seed layer tree hprefix
    have hs : remaining.val.length < 18*(stepWord (Sphincs.layerHeight layer)).val := by
      rw [hremaining, List.length_drop, height_word_val]
      omega
    step with ClimbBridge.climb_key_short_spec dom remaining (stepWord leaf.val) (stepWord (Sphincs.layerHeight layer)) value hs
      as ⟨root,lastAddress,lastReader,hroot,_,hlast⟩
    exact ⟨hroot,hlast.trans (TreePrimitives.frame_prefix _ _ _ _ hf),hidx⟩

@[step] theorem recover_layer_total_with_backend (backend : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Sphincs.Layer) (index : Sphincs.Index)
    (hindex : sourceIndex.val = index.val / 2^(Sphincs.bitsBelowLayer layer)) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1.map nativeNode = (if 1300+18*Sphincs.layerHeight layer ≤ reader.val.length then layerRoot reader.val seed node layer index else none) ∧
      out.2.1.val.take 27 = treePrefix seed layer (Sphincs.treeOfIndex layer index) ∧
      out.2.2.2.val = (Sphincs.treeOfIndex layer index).val ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (1300+18*Sphincs.layerHeight layer)) ⦄ := by
  by_cases hroom : 1300+18*Sphincs.layerHeight layer ≤ reader.val.length
  · simpa only [ite_eq_left hroom] using recover_layer_with_backend backend address reader sourceIndex seed node layer index hindex hroom hseed
  · apply WP.spec_mono (recover_layer_short_with_backend backend address reader sourceIndex seed node layer index hindex (by omega) hseed)
    rintro out ⟨hn,hf,hi⟩
    exact ⟨by simp [hn,hroom],hf,hi,by simp [hn]⟩

end RustCrypto.LayerInput

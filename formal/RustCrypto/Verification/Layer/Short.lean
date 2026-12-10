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
    (layer : Fin 3) (index : Nat)
    (hindex : sourceIndex.val = index / 2^(Sphincs.layerHeights.take layer.val).sum)
    (hshort : reader.val.length < 652+18*(Sphincs.layerHeights.getD layer.val 0)) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord ((Sphincs.layerHeights.getD layer.val 0))) node ⦃ out =>
      out.1 = none ∧ out.2.1.val.take 27 = treePrefix seed layer ((Sphincs.position index layer.val).1) ∧
      out.2.2.2.val = (Sphincs.position index layer.val).1 ⦄ := by
  let tree := (Sphincs.position index layer.val).1
  let leaf := (Sphincs.position index layer.val).2
  let height := Sphincs.layerHeights.getD layer.val 0
  unfold lean_sphincs.verifier.recover_layer
  step with take_layer_typed_spec sourceIndex layer index hindex as ⟨srcLeaf,nextIndex,hl,ht⟩
  have hleaf : leaf < 2^32 := by change (Sphincs.position index layer.val).2 < _; rw [← hl]; exact srcLeaf.bv.isLt
  have hw : srcLeaf = stepWord leaf := by
    apply UScalar.eq_of_val_eq
    exact hl.trans (Nat.mod_eq_of_lt hleaf).symm
  have htree : nextIndex = (⟨BitVec.ofNat 64 tree⟩ : U64) := by
    apply UScalar.eq_of_val_eq
    exact ht.trans (Nat.mod_eq_of_lt (ht ▸ nextIndex.bv.isLt)).symm
  rw [hw,htree]
  step with ContextFrame.set_tree_frame_spec address seed layer.val tree hseed as ⟨layerAddress,hframe⟩
  step with WotsRecover.entry_with_backend backend layerAddress reader node seed layer tree leaf hframe
    as ⟨wots,after,remaining,hwots,hafter,hremaining⟩
  have hprefix := hafter.trans hframe
  have hidx : (⟨BitVec.ofNat 64 tree⟩ : U64).val = tree := htree ▸ ht
  cases wots with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact ⟨True.intro,hprefix,hidx⟩
  | some value =>
    have hroom : 652 ≤ reader.val.length := by
      by_contra h
      simp only [WotsRecover.expectedLeaf, ite_eq_right h, Option.map_some] at hwots
      contradiction
    have henc : (WotsRecover.encoding reader.val seed layer tree leaf node).isNone = false := by
      rw [WotsRecover.expectedLeaf,ite_eq_left hroom] at hwots
      cases he : WotsRecover.encoding reader.val seed layer tree leaf node with
      | none => rw [he] at hwots; cases hwots
      | some => rfl
    have hcons : WotsRecover.consumed reader.val seed layer tree leaf node = 652 := by
      rw [WotsRecover.consumed,ite_eq_right (by omega),henc]
      simp only [Bool.false_eq_true,ite_false,Nat.min_eq_left (by omega : 36 ≤ (reader.val.length-4)/18)]
    rw [hcons] at hremaining
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lean_sphincs.verifier.HYPERTREE]
    step with WotsSource.domain_spec as ⟨dom,hd⟩
    have hf : TreePrimitives.frame dom seed layer tree := hd ▸ TreePrimitives.domain_tree_frame after seed layer tree hprefix
    have hs : remaining.val.length < 18*(stepWord ((Sphincs.layerHeights.getD layer.val 0))).val := by
      rw [hremaining, List.length_drop, height_word_val]
      omega
    step with ClimbBridge.climb_key_short_spec dom remaining (stepWord leaf) (stepWord ((Sphincs.layerHeights.getD layer.val 0))) value hs
      as ⟨root,lastAddress,lastReader,hroot,_,hlast⟩
    exact ⟨hroot,hlast.trans (TreePrimitives.frame_prefix _ _ _ _ hf),hidx⟩

@[step] theorem recover_layer_total_with_backend (backend : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Fin 3) (index : Nat)
    (hindex : sourceIndex.val = index / 2^(Sphincs.layerHeights.take layer.val).sum) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord ((Sphincs.layerHeights.getD layer.val 0))) node ⦃ out =>
      out.1.map nativeNode = (if 652+18*(Sphincs.layerHeights.getD layer.val 0) ≤ reader.val.length then layerRoot reader.val seed node layer index else none) ∧
      out.2.1.val.take 27 = treePrefix seed layer ((Sphincs.position index layer.val).1) ∧
      out.2.2.2.val = (Sphincs.position index layer.val).1 ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (652+18*(Sphincs.layerHeights.getD layer.val 0))) ⦄ := by
  by_cases hroom : 652+18*(Sphincs.layerHeights.getD layer.val 0) ≤ reader.val.length
  · simpa only [ite_eq_left hroom] using recover_layer_with_backend backend address reader sourceIndex seed node layer index hindex hroom hseed
  · apply WP.spec_mono (recover_layer_short_with_backend backend address reader sourceIndex seed node layer index hindex (by omega) hseed)
    rintro out ⟨hn,hf,hi⟩
    exact ⟨by simp only [hn,Option.map_none,ite_eq_right hroom],hf,hi,by simp [hn]⟩

end RustCrypto.LayerInput

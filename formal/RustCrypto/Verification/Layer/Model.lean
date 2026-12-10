module
public import RustCrypto.Verification.Layer.Index
public import RustCrypto.Tree.Primitives
public import RustCrypto.Wots.Entry
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib

def layerRoot (bytes : List U8) (seed node : Node) (layer : Fin 3) (index : Nat) : Option Sphincs.Bytes :=
  Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) index layer.val
    (nativeNode node) (signature (bytes.take (652 + 18 * Sphincs.layerHeights.getD layer.val 0)))

@[step] theorem recover_layer_with_backend (backend : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Fin 3) (index : Nat)
    (hindex : sourceIndex.val = index / 2^(Sphincs.layerHeights.take layer.val).sum)
    (hreader : 652+18*Sphincs.layerHeights.getD layer.val 0 ≤ reader.val.length) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeights.getD layer.val 0)) node ⦃ out =>
      out.1.map nativeNode = layerRoot reader.val seed node layer index ∧
      out.2.1.val.take 27 = treePrefix seed layer.val (Sphincs.position index layer.val).1 ∧
      out.2.2.2.val = (Sphincs.position index layer.val).1 ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (652+18*Sphincs.layerHeights.getD layer.val 0)) ⦄ := by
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
  step with WotsRecover.entry_full_with_backend backend layerAddress reader node seed layer.val tree leaf hframe (by omega)
    as ⟨wots,after,remaining,hwots,hafter,hremaining⟩
  have hprefix := hafter.trans hframe
  have hnext : (⟨BitVec.ofNat 64 tree⟩ : U64).val = tree := htree ▸ ht
  unfold layerRoot Sphincs.verifyLayer
  simp only [show 4 + Sphincs.chainCount * Sphincs.valueBytes = 652 from rfl,
    signature, ← List.map_take, List.take_take, Nat.min_eq_left (show 652 ≤ 652+18*Sphincs.layerHeights.getD layer.val 0 by omega)]
  rw [← hwots]
  cases wots with
  | none =>
    simp only [Option.map_none, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact ⟨rfl,hprefix,hnext,by simp⟩
  | some value =>
    have hr := hremaining (by rfl)
    simp only [Option.map_some, core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,lean_sphincs.verifier.HYPERTREE]
    step with WotsSource.domain_spec as ⟨dom,hd⟩
    have hf : TreePrimitives.frame dom seed layer tree := hd ▸ TreePrimitives.domain_tree_frame after seed layer tree hprefix
    have hroom : 18*height ≤ remaining.val.length := by rw [hr]; exact path_reader _ _ hreader
    step with TreePrimitives.climb_xmss_statement dom remaining seed value layer tree leaf hf hroom hleaf
      as ⟨root,lastAddress,lastReader,hroot,hlast,hrest⟩
    refine ⟨?_,hlast,hnext,fun _ => ?_⟩
    · rw [hroot,hr]
      simp [Bind.bind,signature,List.drop_take,List.map_drop]
      rfl
    · rw [hrest,hr,List.drop_drop]
end RustCrypto.LayerInput

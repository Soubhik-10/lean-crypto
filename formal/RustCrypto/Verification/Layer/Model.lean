module
public import RustCrypto.Verification.Layer.Index
public import RustCrypto.Tree.Primitives
public import RustCrypto.Wots.Entry
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib

def layerRoot (bytes : List U8) (seed node : Node) (layer : Sphincs.Layer) (index : Sphincs.Index) : Option Sphincs.Digest :=
  let tree := Sphincs.treeOfIndex layer index
  let leaf := Sphincs.leafOfIndex layer index
  (WotsRecover.expectedLeaf bytes seed layer tree leaf node).map
    (Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf
      (TreePrimitives.sibling (bytes.drop 1300)) (Sphincs.layerHeight layer))

private theorem consumed_success (bytes : List U8) (seed node : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (value : Node)
    (hroom : 1300 ≤ bytes.length) (hwots : WotsRecover.expectedLeaf bytes seed layer tree leaf node = some (asBits value)) :
    WotsRecover.consumed bytes seed layer tree leaf node = 1300 := by
  have hmin : 72 ≤ (bytes.length-4)/18 := by omega
  rw [WotsRecover.expectedLeaf, ite_eq_left hroom, WotsRecover.canonical_leaf (bytes.drop 4) seed layer tree leaf (asBits node) (WotsRecover.nativeCounter bytes)] at hwots
  unfold WotsRecover.consumed WotsRecover.encoding
  rw [ite_eq_right (by omega : ¬ bytes.length < 4)]
  split <;> rename_i he
  · simp only [Option.isNone_iff_eq_none] at he
    rw [he] at hwots
    contradiction
  · rw [Nat.min_eq_left hmin]

@[step] theorem recover_layer_with_backend (backend : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Sphincs.Layer) (index : Sphincs.Index)
    (hindex : sourceIndex.val = index.val / 2^(Sphincs.bitsBelowLayer layer))
    (hreader : 1300+18*Sphincs.layerHeight layer ≤ reader.val.length) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1.map nativeNode = layerRoot reader.val seed node layer index ∧
      out.2.1.val.take 27 = treePrefix seed layer (Sphincs.treeOfIndex layer index) ∧
      out.2.2.2.val = (Sphincs.treeOfIndex layer index).val ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (1300+18*Sphincs.layerHeight layer)) ⦄ := by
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
  unfold layerRoot
  cases wots with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    exact ⟨by rw [←hwots]; rfl,hprefix,hidx,by simp⟩
  | some value =>
    have hc := consumed_success reader.val seed node layer tree leaf value (by omega) hwots.symm
    rw [hc] at hremaining
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,lean_sphincs.verifier.HYPERTREE]
    step with WotsSource.domain_spec as ⟨dom,hd⟩
    have hf : TreePrimitives.frame dom seed layer tree := hd ▸ TreePrimitives.domain_tree_frame after seed layer tree hprefix
    have hroom : 18*Sphincs.layerHeight layer ≤ remaining.val.length := by rw [hremaining]; exact path_reader _ _ hreader
    step with TreePrimitives.climb_xmss_statement dom remaining seed value layer tree leaf hf hroom
      as ⟨root,lastAddress,lastReader,hroot,hlast,hrest⟩
    refine ⟨?_,hlast,hidx,fun _ => ?_⟩
    · rw [← hwots, hroot, hremaining]
      rfl
    · rw [hrest,hremaining,List.drop_drop]
end RustCrypto.LayerInput

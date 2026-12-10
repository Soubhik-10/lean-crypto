module
public import RustCrypto.Verification.Layer.Short
public import RustCrypto.Wots.Scalar.Entry
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib

@[step] theorem recover_layer_scalar_statement_spec (address : Address) (reader : Slice U8)
    (sourceIndex : U64) (seed node : Node) (layer : Fin 3) (index : Nat)
    (hindex : sourceIndex.val = index / 2^(Sphincs.layerHeights.take layer.val).sum) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord ((Sphincs.layerHeights.getD layer.val 0))) node ⦃ out =>
      out.1.map nativeNode = (if 652+18*(Sphincs.layerHeights.getD layer.val 0) ≤ reader.val.length then layerRoot reader.val seed node layer index else none) ∧
      out.2.1.val.take 27 = treePrefix seed layer (Sphincs.position index layer.val).1 ∧
      out.2.2.2.val = (Sphincs.position index layer.val).1 ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (652+18*(Sphincs.layerHeights.getD layer.val 0))) ⦄ := by
  exact recover_layer_total_with_backend WotsRecover.scalar_backend_contract address reader sourceIndex seed node layer index hindex hseed
end RustCrypto.LayerInput

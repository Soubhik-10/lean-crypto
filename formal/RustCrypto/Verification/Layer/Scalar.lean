module
public import RustCrypto.Verification.Layer.Short
public import RustCrypto.Wots.Scalar.Entry
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.LayerInput
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib

@[step] theorem recover_layer_scalar_statement_spec (address : Address) (reader : Slice U8)
    (sourceIndex : U64) (seed node : Node) (layer : Sphincs.Layer) (index : Sphincs.Index)
    (hindex : sourceIndex.val = index.val / 2^(Sphincs.bitsBelowLayer layer)) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1.map nativeNode = (if 1300+18*Sphincs.layerHeight layer ≤ reader.val.length then layerRoot reader.val seed node layer index else none) ∧
      out.2.1.val.take 27 = treePrefix seed layer (Sphincs.treeOfIndex layer index) ∧
      out.2.2.2.val = (Sphincs.treeOfIndex layer index).val ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (1300+18*Sphincs.layerHeight layer)) ⦄ := by
  exact recover_layer_total_with_backend WotsRecover.scalar_backend_contract address reader sourceIndex seed node layer index hindex hseed
end RustCrypto.LayerInput

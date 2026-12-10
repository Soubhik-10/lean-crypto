module
public import RustCrypto.Wots.Entry
public import RustCrypto.Wots.Avx2.ChainsTotal
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.WotsEthlib

@[step] theorem recover_wots_simd_statement_spec
    (address : Address) (reader : Slice U8) (message seed : Node) (layer tree leaf : Nat)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.recover_wots address reader (stepWord leaf) message ⦃ out =>
      out.1.map TweakableBridge.nativeNode = expectedLeaf reader.val seed layer tree leaf message ∧
      out.2.1.val.take 27 = address.val.take 27 ∧
      out.2.2.val = reader.val.drop (consumed reader.val seed layer tree leaf message) ⦄ :=
  entry_with_backend simd_backend_contract address reader message seed layer tree leaf hframe

end RustCrypto.WotsRecover

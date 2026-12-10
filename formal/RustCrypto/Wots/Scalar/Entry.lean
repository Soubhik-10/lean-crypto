module
public import RustCrypto.Wots.Entry
public import RustCrypto.Wots.Scalar.Chains
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib

theorem scalar_backend_contract : ChainsContract := by
  intro address reader ends digits word seed layer tree leaf hdigits hhead
  apply WP.spec_mono (scalar_chains_total_spec address reader ends digits word seed layer tree leaf hdigits hhead)
  rintro out ⟨hs, ha, hr, he⟩
  have hc : min 72 (reader.val.length/18) = 72 ↔ 1296 ≤ reader.val.length := by omega
  refine ⟨by simpa only [hc] using hs, ha, hr, ?_⟩
  intro hroom
  rw [hc.mpr hroom, ends_full] at he
  exact he

/-- Complete source WOTS verification with canonical counter decoding and all 72 chains. -/
@[step] theorem recover_wots_scalar_statement_spec
    (address : Address) (reader : Slice U8) (message seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.recover_wots address reader (stepWord leaf.val) message ⦃ out =>
      out.1.map asBits = expectedLeaf reader.val seed layer tree leaf message ∧
      out.2.1.val.take 27 = address.val.take 27 ∧
      out.2.2.val = reader.val.drop (consumed reader.val seed layer tree leaf message) ⦄ := by
  exact entry_with_backend scalar_backend_contract address reader message seed layer tree leaf hframe

end RustCrypto.WotsRecover

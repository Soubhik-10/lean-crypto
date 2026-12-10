module
public import RustCrypto.Wots.Recovery.Layout
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge

theorem canonical_leaf (bytes : List U8) (seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (message : Sphincs.Digest)
    (counter : Sphincs.EncodingCounter) :
    Sphincs.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf message
      counter (Sphincs.digestsOfPayload 72 (bytes.map fun b => UInt8.ofBitVec b.bv)) =
      (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
        message counter).map (fun word => Sphincs.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600
          (asBits seed) layer tree leaf (endVector bytes word seed layer tree leaf)) := by
  unfold Sphincs.Verification.otsLeaf
  cases h : Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
      message counter with
  | none => rfl
  | some word =>
    simp only [Bind.bind, Pure.pure, Option.map_some, Implementation.sequenceFin_id]
    rfl
end RustCrypto.WotsRecover

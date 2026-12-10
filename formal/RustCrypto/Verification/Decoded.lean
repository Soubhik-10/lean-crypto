module
public import RustCrypto.Verification.Model
public import RustCrypto.Verification.Layer.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem packed_bytes (bytes : List U8) (h : bytes.length = 5646) :
    (signature bytes h).bytes.toList = bytes.map (fun b => UInt8.ofBitVec b.bv) := by
  simp [signature]

/-- Decode each layer directly at its wire offset in the 5,646-byte signature. -/
theorem layer_root_decoded (sig : Sphincs.Signature) (l : Fin 3) (bytes : List U8)
    (seed node : Node) (idx : Nat)
    (hs : LayerInput.signature bytes = sig.bytes.toList.drop ([3186,3928,4670].getD l.val 0)) :
    LayerInput.layerRoot bytes seed node l idx =
      Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx l.val (nativeNode node)
        ((sig.bytes.toList.drop ([3186,3928,4670].getD l.val 0)).take ([742,742,976].getD l.val 0)) := by
  unfold LayerInput.layerRoot
  rw [←hs]
  unfold LayerInput.signature
  rw [List.map_take]
  rcases l with ⟨n,h⟩
  interval_cases n <;> rfl

end RustCrypto.WholeVerifier

module
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.Layout
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.ForsForest RustCrypto.TweakableBridge

/-- Both verification backends decode the same 198 bytes for each of the 16 FORS trees. -/
theorem canonical_recover_bytes (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (idx : Nat) (signature : Sphincs.Signature)
    (hreader : ForsForest.nativeBytes bytes = signature.bytes.toList.drop 18) :
    canonicalRecover bytes digest seed idx =
      Sphincs.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 (Implementation.digestFields (native digest).toList).2
        ((signature.bytes.toList.drop 18).take 3168) := by
  unfold canonicalRecover
  rw [← hreader]
  simp [ForsForest.nativeBytes]

end RustCrypto.Layout

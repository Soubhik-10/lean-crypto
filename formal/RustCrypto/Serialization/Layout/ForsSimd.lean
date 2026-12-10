module
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.Layout
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.ForsForest RustCrypto.TweakableBridge

/-- Both verification backends decode the same 198 bytes for each of the 28 FORS trees. -/
theorem canonical_recover_bytes (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node)
    (idx : Sphincs.Index) (h : 5544 ≤ bytes.length) :
    canonicalRecover bytes digest seed idx =
      Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx
        (Sphincs.digestForsLeaves digest) (fun tree =>
          Sphincs.ForsTreeOpening.ofBytes (((nativeBytes bytes).drop (198*tree.val)).take 198)) := by
  unfold canonicalRecover
  apply congrArg (Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600
    (nativeNode seed) idx (Sphincs.digestForsLeaves digest))
  funext tree
  have ht : tree.val < 28 := tree.isLt
  simp only [native_list, openingAt_val bytes (198*tree.val) (by omega), nativeBytes, List.map_drop, List.map_take]

end RustCrypto.Layout
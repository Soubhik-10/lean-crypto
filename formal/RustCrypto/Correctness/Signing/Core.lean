module
public import RustCrypto.Signing.Full.Public
public import RustCrypto.Correctness.Trees
public import RustCrypto.Correctness.Wots
public import RustCrypto.Verification.Decoded
public import Sphincs.Codec
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs Sphincs.Verification Sphincs.KeyGenerationAndSigning
local notation "π" => LeanVM.Semantics.keccakF1600

theorem top_tree_zero (index : Index) : treeOfIndex topLayer index = 0 := by
  apply Fin.ext
  exact Nat.div_eq_of_lt index.isLt

/-- A successful signed layer recovers exactly its tree root. -/
theorem layer_signature_root (key : ExpandedKey) (idx : Index) (l : Layer) (msg : Digest)
    (fuel : Nat) (counter : EncodingCounter) (values : ChainIndex → Digest) (sig : SignatureFields)
    (hs : otsSignFrom (m := Id) π key l (treeOfIndex l idx) (leafOfIndex l idx) msg fuel 0 = some (counter,values))
    (hl : sig.layers l = FullSign.layerSignature key idx l counter values) :
    WholeVerifier.layerStep π key.publicSeed idx sig l msg = some (FullSign.rootValue key idx l) := by
  have hleaf := otsLeaf_findCounter π key l (treeOfIndex l idx) (leafOfIndex l idx) msg fuel 0 counter values hs
  simp only [WholeVerifier.layerStep, hl, FullSign.layerSignature, hleaf, Option.map_some, Option.some.injEq]
  apply xmss_fold_path
  · exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · intro z hz
    simp only [layerPath, dite_eq_left hz, hl]
    rfl

theorem signature_fields_bytes (rho : Randomizer) (opening : ForsTreeIndex → ForsTreeOpening)
    (bottom : LayerSignature 0) (middle : LayerSignature 1) (top : LayerSignature 2) :
    (⟨rho,opening,layerSignatures bottom middle top⟩ : SignatureFields).toBytes =
      (((HashSig.littleEndianBytes 18 rho ++ (List.ofFn fun t => (opening t).toBytes).flatten) ++
          bottom.toBytes) ++ middle.toBytes) ++ top.toBytes := by
  have hl : (List.ofFn (fun l => (layerSignatures bottom middle top l).toBytes)).flatten =
      bottom.toBytes ++ middle.toBytes ++ top.toBytes := by
    simp only [layerCount,List.ofFn_succ,List.ofFn_zero,List.flatten_cons,List.flatten_nil,List.append_nil,List.append_assoc]
    rfl
  simp only [SignatureFields.toBytes, hl, List.append_assoc]
end RustCrypto.CanonicalCorrectness

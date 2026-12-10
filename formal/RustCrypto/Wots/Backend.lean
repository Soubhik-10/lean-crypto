module
public import RustCrypto.Wots.Encoding.Read
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib

/-- On short input both backends consume all complete nodes, while only complete signatures are compressed. -/
def ChainsContract : Prop :=
  ∀ (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : Sphincs.Encoding) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex), digitRelation digits word →
    address.val.take 32 = chainHead seed layer tree leaf →
    lean_sphincs.wots.recover_chains address reader digits ends ⦃ out =>
      out.1 = (if 1296 ≤ reader.val.length then some () else none) ∧ out.2.1.val.take 32 = address.val.take 32 ∧
      out.2.2.1.val = reader.val.drop (18*min 72 (reader.val.length/18)) ∧
      (1296 ≤ reader.val.length → out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) =
        ends.map (fun b => UInt8.ofBitVec b.bv) ++ Sphincs.digestsPayload (endVector reader.val word seed layer tree leaf)) ⦄

theorem typed_domain (a : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType)
    (hpre : a.val.take 27 = treePrefix seed layer tree) :
    (WotsSource.domain a (stepWord tag.word) (stepWord leaf.val)).val.take 40 =
      typedKeyHead seed layer tree leaf tag 0 0 := by
  rw [domain_head, hpre]
  simp [treePrefix, typedKeyHead, headBytes, List.take_append, List.take_of_length_le, List.append_assoc]
  decide +kernel

@[step] theorem typed_domain_spec (a : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType) (hpre : a.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.hash.HashContext.set_domain a (stepWord tag.word) (stepWord leaf.val) ⦃ out =>
      out.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0 ⦄ := by
  apply WP.spec_mono (WotsSource.domain_spec a _ _)
  rintro _ rfl
  exact typed_domain a seed layer tree leaf tag hpre

theorem head_prefix (a : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType)
    (h : a.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0) :
    a.val.take 27 = treePrefix seed layer tree := by
  have h27 := congrArg (List.take 27) h
  simpa [treePrefix, typedKeyHead, headBytes, List.take_take, List.take_append, List.take_of_length_le] using h27

theorem native_head (a : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType)
    (h : a.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0) :
    (a.val.take 40).map (fun b => UInt8.ofBitVec b.bv) = HashSig.littleEndianBytes 18 (asBits seed) ++
      (Sphincs.keyAddress tag layer tree leaf 0 0).toBytes := by
  have hb : HashSig.littleEndianBytes 18 (asBits seed) = (native seed).toList := asBits_bytes seed
  rw [h, key_head_native, hb]

theorem hash_leaf (data : List U8) (node seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (ends : Sphincs.ChainIndex → Sphincs.Digest)
    (hn : node.val = (RustCrypto.digest data).val.take 18)
    (h : data.map (fun b => UInt8.ofBitVec b.bv) = (HashSig.littleEndianBytes 18 (asBits seed) ++
      (Sphincs.keyAddress .wotsPublicKey layer tree leaf 0 0).toBytes) ++ Sphincs.digestsPayload ends) :
    asBits node = Sphincs.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
      layer tree leaf ends := by
  change HashSig.ofLittleEndianBytes 18 (native node).toList = _
  rw [native_list, hn, TweakableBridge.truncated_digest, h]
  rfl
end RustCrypto.WotsRecover

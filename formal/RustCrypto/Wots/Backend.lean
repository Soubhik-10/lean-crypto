module
public import RustCrypto.Wots.Encoding.Read
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

/-- Recovery consumes complete 18-byte nodes, in order, until exhaustion or all 36 chains finish. -/
def ChainsContract : Prop :=
  ∀ (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : List Nat) (seed : Node) (layer tree leaf : Nat), digitRelation digits word →
    address.val.take 32 = chainHead seed layer tree leaf →
    lean_sphincs.wots.recover_chains address reader digits ends ⦃ out =>
      out.1 = (if 648 ≤ reader.val.length then some () else none) ∧ out.2.1.val.take 32 = address.val.take 32 ∧
      out.2.2.1.val = reader.val.drop (18*min 36 (reader.val.length/18)) ∧
      (648 ≤ reader.val.length → out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) =
        ends.map (fun b => UInt8.ofBitVec b.bv) ++ (List.ofFn (endVector reader.val word seed layer tree leaf)).flatten) ⦄

@[step] theorem typed_domain_spec (a : Address) (seed : Node) (layer tree leaf tag : Nat)
    (hpre : a.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.hash.HashContext.set_domain a (stepWord tag) (stepWord leaf) ⦃ out =>
      out.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0 ⦄ := by
  apply WP.spec_mono (WotsSource.domain_spec a _ _)
  rintro _ rfl
  exact domain_typed_head a seed layer tree leaf tag hpre

theorem head_prefix (a : Address) (seed : Node) (layer tree leaf tag : Nat)
    (h : a.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0) :
    a.val.take 27 = treePrefix seed layer tree := by
  simpa only [List.take_take,show min 27 40 = 27 by decide,typed_prefix] using congrArg (List.take 27) h

theorem native_head (a : Address) (seed : Node) (layer tree leaf tag : Nat)
    (h : a.val.take 40 = typedKeyHead seed layer tree leaf tag 0 0) :
    (a.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      nativeNode seed ++ Sphincs.address layer tree tag leaf := by
  rw [h,key_head_native]

theorem hash_leaf (data : List U8) (node seed : Node) (layer tree leaf : Nat) (ends : Fin 36 → Sphincs.Bytes)
    (hn : node.val = (RustCrypto.digest data).val.take 18)
    (h : data.map (fun b => UInt8.ofBitVec b.bv) = nativeNode seed ++
      Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf ++ (List.ofFn ends).flatten) :
    nativeNode node = Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
      (Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf) (List.ofFn ends).flatten := by
  rw [nativeNode,native_list,hn,truncated_digest,h]
  rfl

end RustCrypto.WotsRecover

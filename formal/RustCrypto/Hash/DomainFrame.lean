module
public import RustCrypto.Wots.Source
public import RustCrypto.Hash.AddressBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge

def treePrefix (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) : List U8 :=
  seed.val ++ [UScalar.cast .U8 (stepWord layer.val)] ++ (core.num.U64.to_be_bytes (⟨BitVec.ofNat 64 tree.val⟩ : U64)).val

@[simp] theorem zero_word_bytes : (core.num.U32.to_be_bytes 0#u32).val = List.replicate 4 0#u8 := by
  simp [core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes]
  apply UScalar.eq_of_val_eq
  rfl

theorem domain_head (address : Address) (tag pair : U32) :
    (WotsSource.domain address tag pair).val.take 40 = address.val.take 27 ++
      [UScalar.cast .U8 tag] ++ (core.num.U32.to_be_bytes pair).val ++ List.replicate 8 0#u8 := by
  simp [WotsSource.domain, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append,
    List.drop_append, List.append_assoc, List.take_of_length_le]

theorem domain_frame (address : Address) (seed : Node) (layer : U32) (tree : U64)
    (oldTag oldPair old2 old3 tag pair : U32)
    (hhead : address.val.take 40 = headBytes seed layer tree oldTag oldPair old2 old3) :
    (WotsSource.domain address tag pair).val.take 40 = headBytes seed layer tree tag pair 0#u32 0#u32 := by
  have h27 := congrArg (List.take 27) hhead
  rw [List.take_take] at h27
  rw [domain_head, show address.val.take 27 = _ from h27]
  simp [headBytes, List.take_append, List.take_of_length_le, List.append_assoc]

def typedKeyHead (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType) (word2 word3 : Nat) : List U8 :=
  headBytes seed (stepWord layer.val) ⟨BitVec.ofNat 64 tree.val⟩ (stepWord tag.word)
    (stepWord leaf.val) (stepWord word2) (stepWord word3)

theorem key_head_native (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (tag : Sphincs.AddressType) (word2 word3 : Nat) :
    (typedKeyHead seed layer tree leaf tag word2 word3).map (fun b => UInt8.ofBitVec b.bv) =
      (native seed).toList ++ (Sphincs.keyAddress tag layer tree leaf word2 word3).toBytes := by
  have h := canonical_prefix seed (stepWord layer.val) ⟨BitVec.ofNat 64 tree.val⟩ tag
    (stepWord leaf.val) (stepWord word2) (stepWord word3)
  have hl : ((stepWord layer.val).bv.setWidth 8) = BitVec.ofNat 8 layer.val := by
    apply BitVec.eq_of_toNat_eq
    change ((BitVec.ofNat 32 layer.val).setWidth 8).toNat = (BitVec.ofNat 8 layer.val).toNat
    simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
    omega
  rw [hl] at h
  simpa only [typedKeyHead, Sphincs.keyAddress, Sphincs.makeAddress, stepWord] using h

end RustCrypto.WotsEthlib

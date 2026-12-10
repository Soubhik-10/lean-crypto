module
public import RustCrypto.Wots.Chain
public import RustCrypto.Hash.AddressBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain

def domain (address : Address) (tag pair : U32) : Address :=
  Aeneas.Std.Array.from (((address.val.set 27 (UScalar.cast .U8 tag)).setSlice!
    28 (core.num.U32.to_be_bytes pair).val).setSlice! 32 (List.replicate 8 0#u8)) (by simp)

@[step] theorem domain_spec (address : Address) (tag pair : U32) :
    lean_sphincs.hash.HashContext.set_domain address tag pair ⦃ out =>
      out = domain address tag pair ⦄ := by
  apply WP.spec_mono (RustCrypto.set_domain_spec address tag pair)
  intro out hout
  apply Aeneas.Std.Array.ext
  simpa only [domain, Aeneas.Std.Array.from_val] using hout

end RustCrypto.WotsSource

namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge

def treePrefix (seed : Node) (layer tree : Nat) : List U8 :=
  seed.val ++ [UScalar.cast .U8 (stepWord layer)] ++ (core.num.U64.to_be_bytes (⟨BitVec.ofNat 64 tree⟩ : U64)).val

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

def typedKeyHead (seed : Node) (layer tree leaf tag word2 word3 : Nat) : List U8 :=
  headBytes seed (stepWord layer) ⟨BitVec.ofNat 64 tree⟩ (stepWord tag)
    (stepWord leaf) (stepWord word2) (stepWord word3)

theorem key_head_native (seed : Node) (layer tree leaf tag word2 word3 : Nat) :
    (typedKeyHead seed layer tree leaf tag word2 word3).map (fun b => UInt8.ofBitVec b.bv) =
      (native seed).toList ++ Sphincs.address layer tree tag leaf word2 word3 := by
  have u32 (n : Nat) : (stepWord n).val = n % 256^4 := rfl
  have u64 (n : Nat) : (⟨BitVec.ofNat 64 n⟩ : U64).val = n % 256^8 := rfl
  rw [typedKeyHead, canonical_prefix]
  simp only [Sphincs.address, u32, u64, bigEndian_mod _ 1 4 (by decide),
    bigEndian_mod _ 4 4 (by decide), bigEndian_mod _ 8 8 (by decide)]

theorem domain_typed_head (address : Address) (seed : Node) (layer tree leaf tag : Nat)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    (WotsSource.domain address (stepWord tag) (stepWord leaf)).val.take 40 =
      typedKeyHead seed layer tree leaf tag 0 0 := by
  rw [domain_head,hframe]
  simp [typedKeyHead,treePrefix,headBytes,List.append_assoc]
  decide +kernel

theorem typed_prefix (seed : Node) (layer tree leaf tag word2 word3 : Nat) :
    (typedKeyHead seed layer tree leaf tag word2 word3).take 27 = treePrefix seed layer tree := by
  simp [typedKeyHead,treePrefix,headBytes,List.take_append,List.take_of_length_le,List.append_assoc]

end RustCrypto.WotsEthlib

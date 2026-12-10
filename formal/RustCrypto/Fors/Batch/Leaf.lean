module
public import RustCrypto.Fors.OpeningBytes
public import RustCrypto.Tree.ParentBridge
public import RustCrypto.Hash.DomainFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.AddressBridge RustCrypto.WotsEthlib

def forsFrame (address : Address) (seed : Node) (idx : Nat) : Prop :=
  address.val.take 32 =
    (typedKeyHead seed 0 (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 Sphincs.AddressType.forsTree 0 0).take 32

private theorem positioned_head (address : Address) (seed : Node) (idx : Nat)
    (height index : U32) (hframe : forsFrame address seed idx) :
    (positioned address height index).val.take 40 =
      typedKeyHead seed 0 (Sphincs.position idx 0).1 (Sphincs.position idx 0).2
        Sphincs.AddressType.forsTree height.val index.val := by
  unfold forsFrame at hframe
  simp only [positioned, Aeneas.Std.Array.from_val]
  rw [hframe]
  have hw (x : U32) : stepWord x.val = x := by
    apply UScalar.eq_of_val_eq
    change x.val % 4294967296 = x.val
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp [typedKeyHead, headBytes, hw, List.take_append, List.take_of_length_le, List.append_assoc]

theorem positioned_prefix (address : Address) (seed : Node) (idx : Nat)
    (height index : U32) (hframe : forsFrame address seed idx) :
    ((positioned address height index).val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      nativeNode seed ++ Sphincs.address 0 (Sphincs.position idx 0).1 Sphincs.AddressType.forsTree
        (Sphincs.position idx 0).2 height.val index.val := by
  rw [positioned_head _ _ _ _ _ hframe, key_head_native]

theorem positioned_frame (address : Address) (seed : Node) (idx : Nat)
    (height index : U32) (h : forsFrame address seed idx) :
    forsFrame (positioned address height index) seed idx := by
  unfold forsFrame at *
  simpa [positioned, List.take_append, List.take_of_length_le] using h

theorem leaf_step_native (address : Address) (opening : Aeneas.Std.Array U8 198#usize)
    (position : U32) (seed : Node) (idx tree leaf : Nat)
    (hpos : position.val = tree * 1024 + leaf) (hf : forsFrame address seed idx) :
    nativeNode (leafStep address opening position).1 =
      Sphincs.forsNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 tree 0 leaf ((native opening).toList.take 18) ∧
      forsFrame (leafStep address opening position).2 seed idx := by
  let current := positioned address 0#u32 position
  let secret := readNode opening 0
  have hp := positioned_prefix address seed idx 0#u32 position hf
  constructor
  · rw [nativeNode, native_list]
    simp only [leafStep, Aeneas.Std.Array.from_val]
    rw [truncated_digest, List.map_append, hp, hpos]
    have hs := native_read_node opening 0 (by decide)
    simp only [Nat.mul_zero, List.drop_zero] at hs
    rw [← hs]
    rfl
  · have hc := positioned_frame address seed idx 0#u32 position hf
    apply Eq.trans _ hc
    change ((current.setSlice! 40 secret.val).val.take 32) = current.val.take 32
    simp [List.setSlice!, List.take_append, List.take_of_length_le, List.take_take]

end RustCrypto.ForsBatch

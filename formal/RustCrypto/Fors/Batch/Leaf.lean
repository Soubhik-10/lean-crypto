module
public import RustCrypto.Fors.Batch.Source
public import RustCrypto.Tree.ParentBridge
public import RustCrypto.Hash.DomainFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.AddressBridge RustCrypto.WotsEthlib

def forsFrame (address : Address) (seed : Node) (idx : Sphincs.Index) : Prop :=
  address.val.take 32 =
    (typedKeyHead seed 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx) .forsTree 0 0).take 32

private theorem positioned_head (address : Address) (seed : Node) (idx : Sphincs.Index)
    (height index : U32) (hframe : forsFrame address seed idx) :
    (positioned address height index).val.take 40 =
      typedKeyHead seed 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx)
        .forsTree height.val index.val := by
  unfold forsFrame at hframe
  simp only [positioned, Aeneas.Std.Array.from_val]
  rw [hframe]
  have hw (x : U32) : stepWord x.val = x := by
    apply UScalar.eq_of_val_eq
    change x.val % 4294967296 = x.val
    exact Nat.mod_eq_of_lt (by scalar_tac)
  simp [typedKeyHead, headBytes, hw, List.take_append, List.take_of_length_le, List.append_assoc]

theorem positioned_prefix (address : Address) (seed : Node) (idx : Sphincs.Index)
    (height index : U32) (hframe : forsFrame address seed idx) :
    ((positioned address height index).val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 (nativeNode seed) ++
        (Sphincs.forsAddress .forsTree idx height.val index.val).toBytes := by
  have hb : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
  rw [positioned_head _ _ _ _ _ hframe, key_head_native, hb]
  rfl

theorem positioned_frame (address : Address) (seed : Node) (idx : Sphincs.Index)
    (height index : U32) (h : forsFrame address seed idx) :
    forsFrame (positioned address height index) seed idx := by
  unfold forsFrame at *
  simpa [positioned, List.take_append, List.take_of_length_le] using h

/-- The 198-byte opening contains the secret followed by ten siblings, in leaf-to-root order. -/
def nativeOpening (opening : Aeneas.Std.Array U8 198#usize) : Sphincs.ForsTreeOpening :=
  ⟨nativeNode (readNode opening 0), fun l => nativeNode (readNode opening (l.val + 1))⟩

theorem leaf_step_native (address : Address) (opening : Aeneas.Std.Array U8 198#usize)
    (position : U32) (seed : Node) (idx : Sphincs.Index)
    (tree : Sphincs.ForsTreeIndex) (leaf : Sphincs.ForsLeafIndex)
    (hpos : position.val = tree.val * 1024 + leaf.val) (hf : forsFrame address seed idx) :
    nativeNode (leafStep address opening position).1 =
      Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) idx tree leaf (nativeOpening opening).secret ∧
      forsFrame (leafStep address opening position).2 seed idx := by
  let current := positioned address 0#u32 position
  let secret := readNode opening 0
  have hp := positioned_prefix address seed idx 0#u32 position hf
  constructor
  · change HashSig.ofLittleEndianBytes 18 (native (leafStep address opening position).1).toList = _
    rw [native_list]
    simp only [leafStep, Aeneas.Std.Array.from_val]
    rw [truncated_digest, List.map_append, hp]
    change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id)
      LeanVM.Semantics.keccakF1600 (Sphincs.addressedHashInput (nativeNode seed)
        (Sphincs.forsNodeAddress idx tree 0 leaf.val) (HashSig.littleEndianBytes 18 (nativeNode secret))))
    have hb : HashSig.littleEndianBytes 18 (nativeNode secret) = (native secret).toList := asBits_bytes secret
    rw [Sphincs.addressedHashInput, hb, native_list, hpos]
    rfl
  · have hc := positioned_frame address seed idx 0#u32 position hf
    apply Eq.trans _ hc
    change ((current.setSlice! 40 secret.val).val.take 32) = current.val.take 32
    simp [List.setSlice!, List.take_append, List.take_of_length_le, List.take_take]

end RustCrypto.ForsBatch

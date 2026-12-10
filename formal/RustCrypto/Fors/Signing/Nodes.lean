module
public import RustCrypto.Fors.Batch.Leaf
public import RustCrypto.Fors.Signing.Secrets
public import RustCrypto.Fors.Positions
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsPrimitives
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge
open Sphincs.KeyGenerationAndSigning (ExpandedKey forsSecrets)
open lean_sphincs.tree (TreeKind)

def readerAt (key : ExpandedKey) (idx : Sphincs.Index) (t : Sphincs.ForsTreeIndex) (j : Nat) :
    Implementation.Shake256.Reader :=
  ⟨Sphincs.addressedHashInput key.publicSeed (Sphincs.keygenDomainFields (.forsTree idx t))
    key.secretSeed.bytes.toList, 18*j⟩

def kindAt (key : ExpandedKey) (idx : Sphincs.Index) (t : Sphincs.ForsTreeIndex) (j : Nat) : TreeKind :=
  .Fors (stepWord t.val) (stepWord (Sphincs.leafOfIndex 0 idx).val) (readerAt key idx t j)

def frame (address : Address) (seed : Node) (idx : Sphincs.Index) : Prop :=
  address.val.take 27 = treePrefix seed 0 (Sphincs.treeOfIndex 0 idx)

private theorem domain_scoped (a : Address) (seed : Node) (idx : Sphincs.Index) (hf : frame a seed idx) :
    ForsBatch.forsFrame (WotsSource.domain a 3#u32 (stepWord (Sphincs.leafOfIndex 0 idx).val)) seed idx := by
  unfold ForsBatch.forsFrame
  simp [WotsSource.domain, typedKeyHead, headBytes, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append,
    List.drop_append, List.take_of_length_le, List.append_assoc, show a.val.take 27 = _ from hf, treePrefix]
  decide +kernel

private theorem returned_frame (a pos : Address) (seed : Node) (idx : Sphincs.Index)
    (ha : a.val.take 40 = pos.val.take 40) (hp : ForsBatch.forsFrame pos seed idx) : frame a seed idx := by
  have he := congrArg (List.take 27) ha
  have hf := congrArg (List.take 27) hp
  unfold frame
  simp only [List.take_take, show min 27 40 = 27 by decide] at he
  rw [he]
  simpa [List.take_take, typedKeyHead, headBytes, treePrefix, List.take_append,
    List.take_of_length_le, List.append_assoc] using hf

private theorem tree_word (t : Sphincs.ForsTreeIndex) : (stepWord t.val).val = t.val := by
  change t.val % 4294967296 = t.val
  have ht : t.val < 28 := t.isLt
  exact Nat.mod_eq_of_lt (by omega)

private theorem position_eq (a next : Address) (height index : U32) (h : next.val = a.val.take 32 ++
    (core.num.U32.to_be_bytes height).val ++ (core.num.U32.to_be_bytes index).val ++ a.val.drop 40) :
    next = positioned a height index := by
  apply Aeneas.Std.Array.ext
  simpa only [positioned, Aeneas.Std.Array.from_val] using h

theorem leaf_statement (key : ExpandedKey) (idx : Sphincs.Index) (t : Sphincs.ForsTreeIndex)
    (a : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (i : U32) (hi : i.val < 1024)
    (hpk : nativeNode seed = key.publicSeed) (hf : frame a seed idx) :
    lean_sphincs.tree.tree_leaf a secret (kindAt key idx t i.val) i ⦃ out =>
      nativeNode out.1.1 = Sphincs.Verification.forsLeafHash (m := Id) LeanVM.Semantics.keccakF1600
        key.publicSeed idx t (Sphincs.forsLeafOfNat i.val)
        (forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t (Sphincs.forsLeafOfNat i.val)) ∧
      frame out.2.1 seed idx ∧ out.2.2 = kindAt key idx t (i.val+1) ⦄ := by
  let leaf := Sphincs.forsLeafOfNat i.val
  have hil : leaf.val = i.val := Nat.mod_eq_of_lt hi
  have hs := RustCrypto.secret_reader_take_digest key (.forsTree idx t) (2^Sphincs.forsTreeHeight) leaf
  dsimp only at hs
  rw [hil] at hs
  unfold lean_sphincs.tree.tree_leaf kindAt readerAt
  simp only [lean_sphincs.tree.FORS_TREE, lean_sphincs.params.FORS_HEIGHT, alloy_primitives.bits.fixed.FixedBytes.new]
  step with hs as ⟨node, r, hv, hr⟩
  step with WotsSource.domain_spec as ⟨d, hd⟩
  step with ForsPositions.shift_index_spec _ 10#u32 (by rw [tree_word]; exact t.isLt) (by decide) as ⟨shifted, hsh⟩
  step as ⟨joined, hj⟩
  have hjv : joined.val = t.val*1024 + i.val := by
    rw [hj]
    simpa only [tree_word, show 2^(10#u32).val = 1024 by decide] using ForsPositions.joined_index shifted (stepWord t.val) 10#u32 i hsh hi
  step with RustCrypto.set_position_spec as ⟨pos, hpos⟩
  have hp := position_eq d pos 0#u32 joined hpos
  have hfd : ForsBatch.forsFrame d seed idx := hd ▸ domain_scoped a seed idx hf
  have hpfx := ForsBatch.positioned_prefix d seed idx 0#u32 joined hfd
  rw [← hp, hpk] at hpfx
  step with hash_node_statement_spec pos node key.publicSeed (Sphincs.forsAddress .forsTree idx 0 joined.val) hpfx
    as ⟨hashed, next, hh, ha⟩
  refine ⟨?_, returned_frame next pos seed idx ha (hp ▸ ForsBatch.positioned_frame d seed idx 0#u32 joined hfd), ?_⟩
  · change nativeNode node = (forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t) leaf at hv
    rw [hh, hjv, hv]
    simp only [Sphincs.Verification.forsLeafHash, Sphincs.Verification.tweakableHash, Sphincs.hashDomainFields,
      Sphincs.forsNodeAddress, Sphincs.forsTreeHeight, Nat.sub_zero, hil, leaf]
  · rw [hr]

theorem parent_statement (key : ExpandedKey) (idx : Sphincs.Index) (t : Sphincs.ForsTreeIndex)
    (a : Address) (seed : Node) (h i : U32) (left right : Node) (j : Nat)
    (hh : h.val ≤ 10) (hi : i.val < 2^(10-h.val))
    (hpk : nativeNode seed = key.publicSeed) (hf : frame a seed idx) :
    lean_sphincs.tree.tree_parent a (kindAt key idx t j) h i left right ⦃ out =>
      nativeNode out.1 = Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
        key.publicSeed (.forsNode idx t h.val i.val) (Sphincs.nodePayload (nativeNode left) (nativeNode right)) ∧
      frame out.2 seed idx ⦄ := by
  unfold lean_sphincs.tree.tree_parent kindAt
  simp only [lean_sphincs.tree.FORS_TREE, lean_sphincs.params.FORS_HEIGHT, Aeneas.Std.bind_assoc]
  step with WotsSource.domain_spec as ⟨d, hd⟩
  have safe : h.val ≤ (10#u32).val := hh
  step as ⟨bits, hb⟩
  have hbv : bits.val = 10-h.val := by scalar_tac
  step with ForsPositions.shift_index_spec _ bits (by rw [tree_word]; exact t.isLt) (by omega) as ⟨shifted, hsh⟩
  step as ⟨joined, hj⟩
  have hjv : joined.val = t.val*2^(10-h.val) + i.val := by
    rw [hj]
    simpa only [tree_word, hbv] using ForsPositions.joined_index shifted (stepWord t.val) bits i hsh (by rw [hbv]; exact hi)
  step with RustCrypto.set_position_spec as ⟨pos, hpos⟩
  have hp := position_eq d pos h joined hpos
  have hfd : ForsBatch.forsFrame d seed idx := hd ▸ domain_scoped a seed idx hf
  have hpfx := ForsBatch.positioned_prefix d seed idx h joined hfd
  rw [← hp, hpk] at hpfx
  step with hash_parent_statement_spec pos left right false key.publicSeed (Sphincs.forsAddress .forsTree idx h.val joined.val)
    hpfx as ⟨out, hv, ha⟩
  refine ⟨?_, returned_frame _ pos seed idx ha (hp ▸ ForsBatch.positioned_frame d seed idx h joined hfd)⟩
  rw [hv, hjv]
  rfl


/-- The per-tree PRF reader starts at byte zero of the released FORS secret stream. -/
theorem start_reader (key : ExpandedKey) (idx : Sphincs.Index) (t : Sphincs.ForsTreeIndex)
    (a pos : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (shifted : U32)
    (hs : shifted.val = t.val * 1024) (hf : frame a seed idx)
    (ha : pos.val = (WotsSource.domain a 6#u32 (stepWord (Sphincs.leafOfIndex 0 idx).val)).val.take 32 ++
      (core.num.U32.to_be_bytes 0#u32).val ++ (core.num.U32.to_be_bytes shifted).val ++
      (WotsSource.domain a 6#u32 (stepWord (Sphincs.leafOfIndex 0 idx).val)).val.drop 40)
    (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList) :
    lean_sphincs.hash.HashContext.secrets pos secret ⦃ out => out = readerAt key idx t 0 ∧ frame pos seed idx ⦄ := by
  have hw : stepWord (t.val * 1024) = shifted := by
    apply UScalar.eq_of_val_eq
    change (t.val * 1024) % 4294967296 = shifted.val
    rw [← hs, Nat.mod_eq_of_lt (by scalar_tac)]
  have hpos : pos.val.take 40 = typedKeyHead seed 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx)
      .forsPrf 0 (t.val * 1024) := by
    rw [ha]
    simp [typedKeyHead, headBytes, WotsSource.domain, hw, List.set_eq_take_append_cons_drop, List.setSlice!,
      List.take_append, List.drop_append, List.take_of_length_le, List.append_assoc,
      show a.val.take 27 = _ from hf, treePrefix]
    constructor
    · rfl
    · rw [show stepWord 0 = 0#u32 by rfl, zero_word_bytes]
      rfl
  have hframe := congrArg (List.take 27) hpos
  have hbytes : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
  apply WP.spec_mono (hash_context_secrets_spec pos secret)
  intro out ho
  refine ⟨?_, ?_⟩
  · rw [ho, readerAt, List.map_append, hpos, key_head_native, hsk, ← hbytes, hpk]
    rfl
  · simpa [frame, typedKeyHead, headBytes, treePrefix, List.take_take, List.take_append, List.take_of_length_le,
      List.append_assoc] using hframe

end RustCrypto.ForsPrimitives

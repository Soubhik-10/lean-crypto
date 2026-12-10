module
public import RustCrypto.Hash.Core
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto
set_option maxHeartbeats 2000000

@[step] theorem first_chunk_spec (n : Usize) (bytes : Slice U8)
    (h : n.val ≤ bytes.val.length) :
    core.slice.Slice.first_chunk n bytes ⦃ out => out = some (RustParser.readPrefix n bytes h) ⦄ := by
  simp [core.slice.Slice.first_chunk, h, WP.spec_ok]

@[step] theorem node_input_spec (self : lean_sphincs.hash.HashContext)
    (value : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.HashContext.node_input self value ⦃ out =>
      out.1.val = self.val.take 40 ++ value.val ∧
      out.2.val = self.val.setSlice! 40 value.val ⦄ := by
  unfold lean_sphincs.hash.HashContext.node_input
  simp only [lean_sphincs.hash.NODE_INPUT_BYTES, lean_sphincs.hash.PREFIX_BYTES,
    lean_sphincs.params.NODE_BYTES]
  step*
  simp_all [core.option.Option.expect, WP.spec_ok, RustParser.readPrefix,
    List.setSlice!, List.take_append, List.take_of_length_le]

@[step] theorem parent_input_spec (self : lean_sphincs.hash.HashContext)
    (value sibling : Aeneas.Std.Array U8 18#usize) (right : Bool) :
    lean_sphincs.hash.HashContext.parent_input self value sibling right ⦃ out =>
      out.1 = out.2 ∧ out.1.val =
        (self.val.setSlice! 40 (if right then sibling.val else value.val)).setSlice!
          58 (if right then value.val else sibling.val) ⦄ := by
  cases right <;>
    (unfold lean_sphincs.hash.HashContext.parent_input
     simp only [lean_sphincs.hash.NODE_INPUT_BYTES, lean_sphincs.hash.PREFIX_BYTES,
       lean_sphincs.params.NODE_BYTES]
     simp_all
     step*)

@[step] theorem hash_node_spec (self : lean_sphincs.hash.HashContext)
    (value : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.HashContext.hash_node self value ⦃ out =>
      out.1.val = (digest (self.val.take 40 ++ value.val)).val.take 18 ∧
      out.2.val = self.val.setSlice! 40 value.val ⦄ := by
  unfold lean_sphincs.hash.HashContext.hash_node
  simp only [alloy_primitives.utils.keccak256_uncached,
    Shared0T.Insts.CoreConvertAsRef.as_ref,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref]
  step*

@[step] theorem hash_parent_spec (self : lean_sphincs.hash.HashContext)
    (value sibling : Aeneas.Std.Array U8 18#usize) (right : Bool) :
    lean_sphincs.hash.HashContext.hash_parent self value sibling right ⦃ out =>
      let input := (self.val.setSlice! 40 (if right then sibling.val else value.val)).setSlice!
        58 (if right then value.val else sibling.val)
      out.1.val = (digest input).val.take 18 ∧ out.2.val = input ⦄ := by
  unfold lean_sphincs.hash.HashContext.hash_parent
  simp only [alloy_primitives.utils.keccak256_uncached,
    Shared0T.Insts.CoreConvertAsRef.as_ref,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref]
  step*

@[step] theorem encode_spec (self : lean_sphincs.hash.HashContext)
    (message : Aeneas.Std.Array U8 18#usize) (counter : Aeneas.Std.Array U8 4#usize) :
    lean_sphincs.hash.HashContext.encode self message counter ⦃ out =>
      let input := (self.val.setSlice! 40 message.val).setSlice! 58 counter.val
      out.1.val = (digest (input.take 62)).val.take 18 ∧ out.2.val = input ⦄ := by
  unfold lean_sphincs.hash.HashContext.encode
  simp only [lean_sphincs.hash.HashContext.encode.ENCODE_INPUT_BYTES,
    lean_sphincs.hash.NODE_INPUT_BYTES, lean_sphincs.hash.PREFIX_BYTES,
    lean_sphincs.params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.utils.keccak256_uncached,
    Shared0T.Insts.CoreConvertAsRef.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref]
  step*
  simp_all [List.slice]

@[local step] private theorem digest_size :
    lean_sphincs.params.DIGEST_BYTES ⦃ z => z = 39#usize ⦄ := by
  unfold lean_sphincs.params.DIGEST_BYTES lean_sphincs.params.FORS_DIGEST_BYTES
  simp only [lean_sphincs.params.FORS_TREES, lean_sphincs.params.FORS_HEIGHT]
  step*
  all_goals simp_all [Nat.ceilDiv_eq_add_pred_div]
  · scalar_tac
  · apply UScalar.eq_of_val_eq
    simpa

@[local simp] private theorem context_size (c : Aeneas.Std.Array U8 40#usize) :
    c.to_slice.len = 40#usize := by
  apply UScalar.eq_of_val_eq
  simp

@[step] theorem message_digest_spec (public_key message : Aeneas.Std.Array U8 36#usize)
    (randomizer : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest public_key message randomizer ⦃ out =>
      let input := randomizer.val ++ public_key.val ++ [0#u8, 40#u8] ++
        lean_sphincs.params.CONTEXT.val ++ message.val
      out.val = (digest input).val ++
        (digest (input ++ [1#u8])).val.take 7 ⦄ := by
  have contextByte : UScalar.cast .U8 40#usize = 40#u8 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  unfold lean_sphincs.hash.message_digest
  simp only [lean_sphincs.params.NODE_BYTES, lean_sphincs.MESSAGE_BYTES]
  simp only [Shared0T.Insts.CoreConvertAsRef.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.utils.keccak256_uncached,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray, lift, bind_ok, context_size, contextByte]
  step*
  all_goals simp_all [List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

end RustCrypto

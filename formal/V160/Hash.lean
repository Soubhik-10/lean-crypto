module
public import LeanSphincs.Contracts
public import RustCrypto.Hash.Statement
public import RustCrypto.Common.ByteRelations
@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160
open leanSphincs HashSig

set_option maxHeartbeats 1600000

@[local step] private theorem truncate_spec (input : Block 32#usize) :
    hash.truncate input ⦃ out => out.val = input.val.take 20 ⦄ := by
  unfold hash.truncate
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray,
    params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.new]
  step*
  simp_all [List.slice]

private theorem context_length (c : Block 18#usize) : c.to_slice.len = 18#usize := by
  apply UScalar.eq_of_val_eq
  simp

private theorem context_byte : UScalar.cast .U8 18#usize = 18#u8 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

/-- All 40 message bytes are copied into the 120-byte input of the modeled Alloy call. -/
private theorem message_digest (key msg : Block 40#usize) (rho : Block 20#usize) :
    hash.message_digest key msg rho ⦃ out =>
      let input := rho.val ++ key.val ++ [0#u8, 18#u8] ++ params.CONTEXT.val ++ msg.val
      out.val = (RustCrypto.digest input).val ⦄ := by
  unfold hash.message_digest
  simp only [params.NODE_BYTES, lean_sphincs.v160.MESSAGE_BYTES,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, alloy_primitives.utils.keccak256_uncached,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref, lift, bind_ok, context_length, context_byte]
  step*
  simp_all [List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

private theorem initial_randomizer (prf : Block 32#usize) (pk : Block 20#usize) (msg : Block 40#usize) :
    signing.randomizer prf pk msg ⦃ out =>
      let input := prf.val ++ pk.val ++ [0#u8, 18#u8] ++ params.CONTEXT.val ++ msg.val
      out.val = (RustCrypto.digest input).val.take 20 ⦄ := by
  unfold signing.randomizer
  simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.utils.keccak256_uncached, Shared0T.Insts.CoreConvertAsRef.as_ref,
    Slice.Insts.CoreConvertAsRefSlice.as_ref, Array.Insts.ZeroizeZeroize.zeroize,
    lift, bind_ok, context_length, context_byte]
  step*
  simp_all [List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

private theorem keccak_input (xs : List U8) :
    native (RustCrypto.digest xs).val = keccak (native xs) := by
  unfold native
  rw [RustCrypto.ByteBridge.digest_native, show RustCrypto.bytes xs = ⟨(native xs).toArray⟩ by
    simp [RustCrypto.bytes, native, RustCrypto.ByteBridge.byte_native_eq],
    Batching.KeccakModel.keccak256_bytes]
  rfl

private theorem framed (x y m : List U8) :
    native (x ++ y ++ [0#u8, 18#u8] ++ params.CONTEXT.val ++ m) =
      native x ++ native y ++ Spec.FRAME ++ native m := by
  have ctx : native params.CONTEXT.val = Spec.CONTEXT := by with_unfolding_all rfl
  simp only [native, List.map_append, List.append_assoc]
  rw [show params.CONTEXT.val.map (fun b => UInt8.ofBitVec b.bv) = Spec.CONTEXT from ctx]
  rfl

theorem digest_bytes (key msg : Block 40#usize) (rho : Block 20#usize) :
    hash.message_digest key msg rho ⦃ out =>
      native out.val = run (Spec.keccak256 (native rho.val ++ native key.val ++
        Spec.FRAME ++ native msg.val)) ⦄ := by
  apply WP.spec_mono (message_digest key msg rho)
  intro out h
  rw [h, keccak_input, framed, run_hash]

theorem randomizer_bytes (prf : Block 32#usize) (pk : Block 20#usize) (msg : Block 40#usize) :
    signing.randomizer prf pk msg ⦃ out =>
      native out.val = (run (Spec.keccak256 (native prf.val ++ native pk.val ++
        Spec.FRAME ++ native msg.val))).take Spec.N ⦄ := by
  apply WP.spec_mono (initial_randomizer prf pk msg)
  intro out h
  rw [h, show ∀ xs, native (xs.take 20) = (native xs).take 20 from fun _ => List.map_take ..,
    keccak_input, framed, run_hash]
  rfl

end V160.Source

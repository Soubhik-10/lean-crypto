module
public import RustCrypto.Hash.Secrets
public import RustCrypto.Hash.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.SigningBytes
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

def seedTag : List U8 := [108#u8,101#u8,97#u8,110#u8,83#u8,80#u8,72#u8,73#u8,78#u8,67#u8,83#u8]

@[simp] theorem seed_tag_spec : lean_sphincs.params.SEED_TAG.val = seedTag := by
  simp [lean_sphincs.params.SEED_TAG, seedTag]

@[simp] theorem tag_length_cast (tag : Aeneas.Std.Array U8 11#usize) :
    UScalar.cast .U8 tag.to_slice.len = 11#u8 := by
  apply UScalar.eq_of_val_eq
  simp [UScalar.cast_val_eq]

theorem write_byte {n : Usize} (a : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexUsizeSlice U8)) a i
      ⦃ _ back => ∀ b, (back b).val = a.val.set i.val b ⦄ := by
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexUsizeSlice]
  step*
  simp_all [Aeneas.Std.Array.from_slice, Aeneas.Std.Array.to_slice]

def statementSeed (seed : Aeneas.Std.Array U8 32#usize) : Sphincs.SecretKey :=
  ⟨⟨(seed.val.map fun b => UInt8.ofBitVec b.bv).toArray, by simp⟩⟩

/-- Expansion of every Rust secret seed yields both fields of the pinned statement. -/
@[step] theorem expand_key_spec (seed : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.signing.expand_key seed ⦃ pk prf =>
      let input := Sphincs.schemeTag ++ List.replicate 6 0 ++ Sphincs.bigEndian 1 Sphincs.keptHeight ++
        Sphincs.address 0 0 Sphincs.AddressType.keys ++ (statementSeed seed).bytes.toList
      let expanded := Sphincs.shake (m := Id) LeanVM.Semantics.keccakF1600 input 50
      pk.val.map (fun b => UInt8.ofBitVec b.bv) = expanded.take 18 ∧
      prf.val.map (fun b => UInt8.ofBitVec b.bv) = expanded.drop 18 ⦄ := by
  have sameSeed : seed.val.map (fun b => UInt8.ofBitVec b.bv) = (statementSeed seed).bytes.toList := by
    simp [statementSeed]
  unfold lean_sphincs.signing.expand_key
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, lean_sphincs.params.SEED_TAG,
    lean_sphincs.params.NODE_BYTES, lean_sphincs.params.KEPT_HEIGHT,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray,
    alloy_primitives.bits.fixed.FixedBytes.new]
  step*
  step with write_byte (index_mut_back s3) i1 (by scalar_tac) as ⟨_, back, hback⟩
  step*
  have hprefix : (address1.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      Sphincs.schemeTag ++ List.replicate 6 0 ++ Sphincs.bigEndian 1 Sphincs.keptHeight ++ Sphincs.address 0 0 Sphincs.AddressType.keys := by
    rw [address1_post, address_post, hback, s1_post2, s3_post, s2_post, i1_post, i2_post]
    simp [List.setSlice!, Aeneas.Std.Array.to_slice, core.num.U32.to_be_bytes]
    decide +kernel
  have hs : secrets = Implementation.Shake256.finalize
      ((Sphincs.schemeTag ++ List.replicate 6 0 ++ Sphincs.bigEndian 1 Sphincs.keptHeight ++ Sphincs.address 0 0 Sphincs.AddressType.keys) ++ (statementSeed seed).bytes.toList) := by
    rw [secrets_post, List.map_append, hprefix, sameSeed]
  rw [a_post, a1_post, secrets1_post, hs]
  simpa only [List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec, List.map_id_fun', id_eq,
    Implementation.Shake256.update, List.nil_append,
    Implementation.Shake256.read, Implementation.Shake256.finalize]
    using Prod.mk.inj (Implementation.Shake256.read_expandKey LeanVM.Semantics.keccakF1600 (statementSeed seed) Sphincs.keptHeight)

@[local simp] private theorem context_length (ctx : Aeneas.Std.Array U8 40#usize) :
    ctx.to_slice.len = 40#usize := by
  apply UScalar.eq_of_val_eq
  simp

/-- The source randomizer hashes the secret PRF key, public seed and framed message. -/
@[step] theorem randomizer_spec (sk_prf : Aeneas.Std.Array U8 32#usize)
    (pk_seed : Aeneas.Std.Array U8 18#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.randomizer sk_prf pk_seed message ⦃ out =>
      out.val = (RustCrypto.digest (sk_prf.val ++ pk_seed.val ++ [0#u8, 40#u8] ++
        lean_sphincs.params.CONTEXT.val ++ message.val)).val.take 18 ⦄ := by
  have cast_length : UScalar.cast .U8 40#usize = 40#u8 := by
    apply UScalar.eq_of_val_eq
    simp [UScalar.cast_val_eq]
  unfold lean_sphincs.signing.randomizer
  simp only [lean_sphincs.params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.utils.keccak256_uncached, Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref]
  step*
  all_goals simp_all [List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

end RustCrypto.SigningBytes

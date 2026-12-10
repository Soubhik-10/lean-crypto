module
public import RustCrypto.Tree.Build.RootBridge
public import RustCrypto.Signing.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.KeyGen
open RustCrypto.WotsChain RustCrypto.AddressBridge
open Sphincs.KeyGenerationAndSigning

private theorem pk_bytes (fields : Sphincs.PublicKeyFields) : fields.toPublicKey.bytes.toList = fields.toBytes := by
  have hlen : fields.toBytes.length = 36 := by simp [Sphincs.PublicKeyFields.toBytes, HashSig.littleEndianBytes]
  apply List.ext_getElem
  · simp [hlen]
  · intro i hi hj
    simp only [Sphincs.PublicKeyFields.toPublicKey, Vector.toList_ofFn, List.getElem_ofFn]
    exact List.getD_eq_getElem _ _ hj

@[step] theorem max_tree_height_spec : lean_sphincs.params.MAX_TREE_HEIGHT ⦃ out => out = 10#usize ⦄ := by
  unfold lean_sphincs.params.MAX_TREE_HEIGHT
  step as ⟨h, hh⟩
  have hten : h = 10#u32 := by simpa [lean_sphincs.params.LAYER_HEIGHTS, Aeneas.Std.Array.make] using hh
  rw [hten]
  apply UScalar.eq_of_val_eq
  scalar_tac

/-- The 36 bytes returned by production key generation equal the pinned scheme for every seed. -/
theorem key_gen_statement (secret : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.signing.key_gen secret ⦃ out =>
      (native out).toList = (keygen (m := Id) LeanVM.Semantics.keccakF1600 (SigningBytes.statementSeed secret)).bytes.toList ⦄ := by
  let key := expandKey (m := Id) LeanVM.Semantics.keccakF1600 (SigningBytes.statementSeed secret)
  unfold lean_sphincs.signing.key_gen
  step with SigningBytes.expand_key_spec secret as ⟨pk, prf, hpk, hprf⟩
  change asBits pk = key.publicSeed at hpk
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head, restore, hhead, hlen, hrestore⟩
  step as ⟨copied, hcopied⟩
  have hs : (restore copied).val.take 18 = pk.val := by
    rw [hrestore, hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  step with RustCrypto.context_new_spec as ⟨address, ha⟩
  step with RustCrypto.set_tree_spec as ⟨top, ht⟩
  have hf : top.val.take 27 = pk.val ++ [UScalar.cast .U8 (stepWord Sphincs.topLayer.val)] ++
      (core.num.U64.to_be_bytes (0#u64)).val := by
    rw [ht, ha, hs]
    simp [List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append, List.drop_append,
      List.append_assoc, List.take_of_length_le, Sphincs.topLayer, stepWord]
    decide +kernel
  have hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList := by
    change _ = (SigningBytes.statementSeed secret).bytes.toList
    simp [SigningBytes.statementSeed]
  step with max_tree_height_spec as ⟨height, hh⟩
  rw [hh]
  step as ⟨height32, h32⟩
  have h32' : height32 = 10#u32 := by apply UScalar.eq_of_val_eq; scalar_tac
  rw [h32']
  step as ⟨path, back, hpath, hback⟩
  step with BuildRoot.build_xmss_statement key top pk secret Sphincs.topLayer 0 10#u32 0#u32 path
    (by decide) hpk hsk hf as ⟨root, lastAddress, lastPath, hroot, hframe⟩
  step as ⟨tail, restoreTail, htail, htailLen, hrestoreTail⟩
  have tail_len : tail.length = root.to_slice.length := by rw [htailLen]; simp
  step as ⟨copiedRoot, hcopiedRoot⟩
  have hraw : (restoreTail copiedRoot).val = pk.val ++ root.val := by
    rw [hrestoreTail, hcopiedRoot, hrestore, hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  rw [native_list, hraw, List.map_append]
  change (native pk).toList ++ (native root).toList = _
  rw [← asBits_bytes pk, ← asBits_bytes root, hpk]
  rw [hroot]
  change _ = (Sphincs.PublicKeyFields.toPublicKey ⟨key.publicSeed, _⟩).bytes.toList
  rw [pk_bytes]
  rfl
end RustCrypto.KeyGen

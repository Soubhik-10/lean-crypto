module
public import LeanSphincs.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto

@[step] theorem hash_context_secrets_spec (self : lean_sphincs.hash.HashContext)
    (seed : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.hash.HashContext.secrets self seed ⦃ out =>
      out = Implementation.Shake256.finalize
        ((self.val.take 40 ++ seed.val).map fun b => UInt8.ofBitVec b.bv) ⦄ := by
  unfold lean_sphincs.hash.HashContext.secrets
  delta sha3.Shake256.Insts.CoreDefaultDefault.default sha3.Shake256.Insts.Digest_1Update.update sha3.Shake256.Insts.Digest_1ExtendableOutputShake256Reader.finalize_xof
  simp only [lean_sphincs.hash.PREFIX_BYTES,
    lean_sphincs.params.NODE_BYTES, sha3.Shake256.Insts.DigestUpdate.update,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,
    sha3.Shake256.Insts.DigestExtendableOutputShake256Reader.finalize_xof]
  step*
  simp_all [List.slice, Implementation.Shake256.update, Aeneas.Std.Array.to_slice]

@[step] theorem secret_reader_take_spec (reader : lean_sphincs.hash.SecretReader) (n : Usize) :
    lean_sphincs.hash.SecretReader.take n reader ⦃ bytes next =>
      let output := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 reader n.val
      bytes.val = output.1.map (fun b => (⟨b.toBitVec⟩ : U8)) ∧ next = output.2 ⦄ := by
  unfold lean_sphincs.hash.SecretReader.take
  delta Aeneas.Std.Array.to_slice_mut sha3.Shake256Reader.Insts.Digest_1XofReader.read
  simp [lift, Aeneas.Std.Array.to_slice, Aeneas.Std.Array.from_slice,
    sha3.Shake256Reader.Insts.DigestXofReader.read, Implementation.Shake256.read_length,
    WP.spec_ok]

/-- At the FORS leaf or WOTS chain cursor, the translated read produces the indexed
digest of the upstream statement and advances to the next secret. -/
theorem secret_reader_take_digest (key : Sphincs.KeyGenerationAndSigning.ExpandedKey)
    (domain : Sphincs.KeygenDomain) (count : Nat) (i : Fin count) :
    let input := Sphincs.addressedHashInput key.publicSeed (Sphincs.keygenDomainFields domain)
      key.secretSeed.bytes.toList
    let reader : lean_sphincs.hash.SecretReader := ⟨input, 18 * i.val⟩
    lean_sphincs.hash.SecretReader.take 18#usize reader ⦃ bytes next =>
      HashSig.ofLittleEndianBytes 18 (bytes.val.map fun b => UInt8.ofBitVec b.bv) =
        (Sphincs.KeyGenerationAndSigning.secrets (m := Id) LeanVM.Semantics.keccakF1600 key domain count) i ∧
      next = {reader with offset := 18 * (i.val + 1)} ⦄ := by
  dsimp only
  apply WP.spec_mono (secret_reader_take_spec _ 18#usize)
  rintro ⟨bytes, next⟩ ⟨hb, hn⟩
  constructor
  · rw [hb]
    have hn : (18#usize).val = 18 := by scalar_tac
    simpa only [hn, List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec, List.map_id_fun', id_eq,
      Sphincs.addressedHashInput, Implementation.Shake256.finalize, Implementation.Shake256.update, List.nil_append]
      using Implementation.Shake256.read_secret LeanVM.Semantics.keccakF1600 key domain count i
  · rw [hn]
    simp [Implementation.Shake256.read, Nat.mul_add]

end RustCrypto

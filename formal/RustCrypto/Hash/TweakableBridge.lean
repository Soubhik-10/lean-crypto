module
public import RustCrypto.Hash.AddressBridge
public import RustCrypto.Hash.Primitives
public import RustCrypto.Hash.Statement
public import RustCrypto.Common.ByteRelations
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TweakableBridge
open RustCrypto.AddressBridge

abbrev nativeNode (node : Aeneas.Std.Array U8 18#usize) : Sphincs.Digest := asBits node

theorem truncate_bytes (xs : List UInt8) (h : xs.length = 32) :
    HashSig.ofLittleEndianBytes 18 (xs.take 18) =
      Sphincs.truncateHash (HashSig.ofLittleEndianBytes 32 xs) := by
  let digest := HashSig.ofLittleEndianBytes 32 xs
  have he := HashSig.littleEndianBytes_ofLittleEndianBytes h
  change HashSig.littleEndianBytes 32 digest = xs at he
  have hbytes : (HashSig.littleEndianBytes 32 digest).take 18 =
      HashSig.littleEndianBytes 18 (Sphincs.truncateHash digest) := by
    apply List.ext_getElem
    · simp [HashSig.littleEndianBytes]
    · intro i hi hj
      have hpos : i < 18 := by simpa [HashSig.littleEndianBytes] using hj
      simp only [List.getElem_take, HashSig.littleEndianBytes, List.getElem_ofFn]
      apply UInt8.toBitVec_inj.1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      have hl : 8*i+j < Sphincs.digestBits := by change 8*i+j < 144; omega
      change (digest.extractLsb' (8*i) 8).getLsbD j =
        (((digest.extractLsb' 0 Sphincs.digestBits).extractLsb' (8*i) 8).getLsbD j)
      simp only [BitVec.getLsbD_extractLsb',
        decide_eq_true hj, decide_eq_true hl, Bool.true_and, Nat.zero_add]
  rw [he] at hbytes
  rw [hbytes]
  exact HashSig.ofLittleEndianBytes_littleEndianBytes 18 (Sphincs.truncateHash digest)

theorem hash_bytes (input : List U8) :
    asBits (RustCrypto.digest input) =
      HashSig.ofLittleEndianBytes 32 (EthLib.Cryptography.Hash.Keccak.keccak256
        (RustCrypto.bytes input)).toList := by
  change HashSig.ofLittleEndianBytes 32 (native (RustCrypto.digest input)).toList = _
  rw [native_list, ByteBridge.digest_native]

theorem digest_statement (input : List U8) :
    asBits (RustCrypto.digest input) = HashSig.OverPermutation.keccakHash (m := Id)
      LeanVM.Semantics.keccakF1600 (input.map (fun b => UInt8.ofBitVec b.bv)) := by
  rw [hash_bytes, show RustCrypto.bytes input = ⟨(input.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩ by
    simp [RustCrypto.bytes, ByteBridge.byte_native_eq], Batching.KeccakModel.keccak256_bytes]
  rfl

theorem truncated_digest (input : List U8) :
    HashSig.ofLittleEndianBytes 18 (((RustCrypto.digest input).val.take 18).map (fun b => UInt8.ofBitVec b.bv)) =
      Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id)
        LeanVM.Semantics.keccakF1600 (input.map (fun b => UInt8.ofBitVec b.bv))) := by
  rw [List.map_take, truncate_bytes _ (by simp), ← digest_statement]
  rfl

/-- A single production chain hash equals the release's addressed hash at the encoded address. -/
@[step] theorem hash_node_statement_spec (address : lean_sphincs.hash.HashContext) (value : Aeneas.Std.Array U8 18#usize)
    (seed : Sphincs.PublicParameter) (adr : Sphincs.Address)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ adr.toBytes) :
    lean_sphincs.hash.HashContext.hash_node address value ⦃ out =>
      nativeNode out.1 = Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr
        (HashSig.littleEndianBytes 18 (nativeNode value)) ∧ out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (RustCrypto.hash_node_spec address value)
  rintro ⟨node,next⟩ ⟨hout,hnext⟩
  constructor
  · have hb : HashSig.littleEndianBytes 18 (nativeNode value) = (native value).toList := asBits_bytes value
    change HashSig.ofLittleEndianBytes 18 (native node).toList = _
    rw [native_list, hout, truncated_digest, List.map_append, hprefix]
    change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id)
      LeanVM.Semantics.keccakF1600 (Sphincs.addressedHashInput seed adr (HashSig.littleEndianBytes 18 (nativeNode value))))
    rw [Sphincs.addressedHashInput, hb, native_list]
  · simp [hnext, List.setSlice!, List.take_of_length_le]

end RustCrypto.TweakableBridge

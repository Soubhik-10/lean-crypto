module
public import RustCrypto.Hash.AddressBridge
public import RustCrypto.Hash.Primitives
public import RustCrypto.Hash.Statement
public import RustCrypto.Common.ByteRelations
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TweakableBridge
open RustCrypto.AddressBridge

abbrev nativeNode (node : Aeneas.Std.Array U8 18#usize) : Sphincs.Bytes := (native node).toList

/-- All 32 bytes from the modeled Alloy hash equal the concrete beta.3 hash. -/
theorem digest_statement (input : List U8) :
    (native (RustCrypto.digest input)).toList =
      Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 (input.map (fun b => UInt8.ofBitVec b.bv)) := by
  rw [native_list, ByteBridge.digest_native, show RustCrypto.bytes input = ⟨(input.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩ by
    simp [RustCrypto.bytes, ByteBridge.byte_native_eq], Batching.KeccakModel.keccak256_bytes]
  rfl

theorem truncated_digest (input : List U8) :
    ((RustCrypto.digest input).val.take 18).map (fun b => UInt8.ofBitVec b.bv) =
      (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 (input.map (fun b => UInt8.ofBitVec b.bv))).take 18 := by
  rw [List.map_take, ← digest_statement, native_list]

@[step] theorem hash_node_statement_spec (address : lean_sphincs.hash.HashContext) (value : Aeneas.Std.Array U8 18#usize)
    (seed adr : Sphincs.Bytes)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) = seed ++ adr) :
    lean_sphincs.hash.HashContext.hash_node address value ⦃ out =>
      nativeNode out.1 = Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr (nativeNode value) ∧
        out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (RustCrypto.hash_node_spec address value)
  rintro ⟨node,next⟩ ⟨hout,hnext⟩
  constructor
  · rw [nativeNode, native_list, hout, truncated_digest, List.map_append, hprefix]
    rfl
  · simp [hnext, List.setSlice!, List.take_of_length_le]

end RustCrypto.TweakableBridge

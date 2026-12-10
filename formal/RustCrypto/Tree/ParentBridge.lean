module
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TweakableBridge
open RustCrypto.AddressBridge

theorem parent_input_layout (address : lean_sphincs.hash.HashContext) (value sibling : Aeneas.Std.Array U8 18#usize)
    (right : Bool) :
    ((address.val.setSlice! 40 (if right then sibling.val else value.val)).setSlice!
      58 (if right then value.val else sibling.val)) =
      address.val.take 40 ++ (if right then sibling.val else value.val) ++ (if right then value.val else sibling.val) := by
  cases right <;> simp [List.setSlice!, List.take_append, List.append_assoc, List.take_of_length_le]

/-- The translated Merkle step hashes the ordered children at the release address. -/
@[step] theorem hash_parent_statement_spec (address : lean_sphincs.hash.HashContext) (value sibling : Aeneas.Std.Array U8 18#usize)
    (right : Bool) (seed : Sphincs.PublicParameter) (adr : Sphincs.Address)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ adr.toBytes) :
    lean_sphincs.hash.HashContext.hash_parent address value sibling right ⦃ out =>
      nativeNode out.1 = Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr
        (if right then Sphincs.nodePayload (nativeNode sibling) (nativeNode value)
         else Sphincs.nodePayload (nativeNode value) (nativeNode sibling)) ∧
        out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (RustCrypto.hash_parent_spec address value sibling right)
  rintro ⟨node,next⟩ ⟨hout,hnext⟩
  rw [parent_input_layout] at hout hnext
  constructor
  · have hb (x : Aeneas.Std.Array U8 18#usize) : HashSig.littleEndianBytes 18 (nativeNode x) = (native x).toList := asBits_bytes x
    change HashSig.ofLittleEndianBytes 18 (native node).toList = _
    rw [native_list, hout, truncated_digest]
    cases right <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, List.map_append, hprefix, Sphincs.Verification.addressedHash,
        Sphincs.addressedHashInput, Sphincs.nodePayload, hb, native_list, List.append_assoc, Bind.bind, Pure.pure] <;> rfl
  · simp [hnext]

end RustCrypto.TweakableBridge

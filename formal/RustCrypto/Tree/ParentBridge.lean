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

/-- The Rust Merkle step hashes the ordered children and preserves the address. -/
@[step] theorem hash_parent_statement_spec (address : lean_sphincs.hash.HashContext) (value sibling : Aeneas.Std.Array U8 18#usize)
    (right : Bool) (seed adr : Sphincs.Bytes)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) = seed ++ adr) :
    lean_sphincs.hash.HashContext.hash_parent address value sibling right ⦃ out =>
      nativeNode out.1 = Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr
        (if right then nativeNode sibling ++ nativeNode value else nativeNode value ++ nativeNode sibling) ∧
        out.2.val.take 40 = address.val.take 40 ⦄ := by
  apply WP.spec_mono (RustCrypto.hash_parent_spec address value sibling right)
  rintro ⟨node,next⟩ ⟨hout,hnext⟩
  rw [parent_input_layout] at hout hnext
  constructor
  · rw [nativeNode, native_list, hout, truncated_digest, List.map_append, List.map_append, hprefix]
    cases right <;> simp only [Bool.false_eq_true, ite_false, ite_true, Sphincs.tweakableHash, nativeNode,
      native_list, Functor.map, List.append_assoc] <;> rfl
  · simp [hnext]

end RustCrypto.TweakableBridge

module
public import RustCrypto.Tree.ParentBridge
public import RustCrypto.Tree.Climb
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ClimbBridge
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.Climb

theorem half_position_val (position : U32) : (halfPosition position).val = position.val / 2 := by
  change (position.bv >>> 1).toNat = position.bv.toNat / 2
  simp only [BitVec.toNat_ushiftRight,Nat.shiftRight_eq_div_pow]

theorem right_position (position : U32) :
    ((position &&& 1#u32) != 0#u32) = decide (position.val % 2 ≠ 0) := by
  have hzero : (0#u32).val = 0 := rfl
  have hone : (1#u32).val = 1 := rfl
  have hz : position &&& 1#u32 = 0#u32 ↔ position.val % 2 = 0 := by
    constructor
    · intro h
      have hv := congrArg UScalar.val h
      simpa only [UScalar.val_and,hone,hzero,Nat.and_one_is_mod] using hv
    · intro h
      apply UScalar.eq_of_val_eq
      simpa only [UScalar.val_and,hone,hzero,Nat.and_one_is_mod] using h
  by_cases h : position.val % 2 = 0
  · have he := hz.mpr h
    simp only [he,bne_self_eq_false,h,ne_eq,not_true_eq_false,decide_false]
  · have he : position &&& 1#u32 ≠ 0#u32 := fun he => h (hz.mp he)
    simp only [bne_iff_ne,he,h,ne_eq,not_false_eq_true,decide_true]

theorem step_word_value (n : Nat) (h : n < 4294967296) : (stepWord n).val = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt h

theorem parent_step_native (address : Address) (node sibling : Node) (position : U32)
    (seed : Sphincs.PublicParameter) (adr : Sphincs.Address)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 seed ++ adr.toBytes) :
    nativeNode (parentStep address position node sibling).1 =
      Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr
        (if (position &&& 1#u32) != 0#u32 then Sphincs.nodePayload (nativeNode sibling) (nativeNode node)
         else Sphincs.nodePayload (nativeNode node) (nativeNode sibling)) ∧
      (parentStep address position node sibling).2.val.take 40 = address.val.take 40 := by
  have hb (x : Node) : HashSig.littleEndianBytes 18 (nativeNode x) = (native x).toList := asBits_bytes x
  constructor
  · change HashSig.ofLittleEndianBytes 18 (native (parentStep address position node sibling).1).toList = _
    rw [native_list]
    simp only [parentStep, Aeneas.Std.Array.from_val, parentBytes, parent_input_layout]
    rw [truncated_digest]
    cases hr : ((position &&& 1#u32) != 0#u32) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, List.map_append, hprefix, Sphincs.Verification.addressedHash,
        Sphincs.addressedHashInput, Sphincs.nodePayload, hb, native_list, List.append_assoc, Bind.bind, Pure.pure] <;> rfl
  · simp only [parentStep, parentBytes, Aeneas.Std.Array.from_val, parent_input_layout]
    simp

end RustCrypto.ClimbBridge

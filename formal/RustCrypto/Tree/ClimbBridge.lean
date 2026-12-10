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
    (seed adr : Sphincs.Bytes)
    (hprefix : (address.val.take 40).map (fun b => UInt8.ofBitVec b.bv) = seed ++ adr) :
    nativeNode (parentStep address position node sibling).1 =
      Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 seed adr
        (if (position &&& 1#u32) != 0#u32 then nativeNode sibling ++ nativeNode node
         else nativeNode node ++ nativeNode sibling) ∧
      (parentStep address position node sibling).2.val.take 40 = address.val.take 40 := by
  constructor
  · rw [nativeNode, native_list]
    simp only [parentStep, Aeneas.Std.Array.from_val, parentBytes, parent_input_layout]
    rw [truncated_digest, List.map_append, List.map_append, hprefix]
    cases ((position &&& 1#u32) != 0#u32) <;>
      simp only [Bool.false_eq_true, ite_false, ite_true, Sphincs.tweakableHash, nativeNode,
        native_list, Functor.map, List.append_assoc] <;> rfl
  · simp only [parentStep, parentBytes, Aeneas.Std.Array.from_val, parent_input_layout]
    simp

/-- The release's path fold starting at an arbitrary level, for a source loop invariant. -/
def foldLevels (hash : Nat → Nat → Sphincs.Bytes → Sphincs.Bytes) (sibling : Nat → Sphincs.Bytes)
    (leaf level fuel : Nat) (value : Sphincs.Bytes) : Sphincs.Bytes :=
  (((List.range' level fuel).map sibling).zipIdx level).foldlM (m := Id) (fun v (s,z) =>
    hash (z+1) (leaf / 2^(z+1)) (if leaf / 2^z % 2 = 0 then v ++ s else s ++ v)) value

theorem climb_levels (hash : Nat → Nat → Sphincs.Bytes → Sphincs.Bytes) (sibling : Nat → Sphincs.Bytes)
    (leaf count : Nat) (value : Sphincs.Bytes) :
    Sphincs.climb (m := Id) hash value leaf ((List.range count).map sibling) =
      foldLevels hash sibling leaf 0 count value := by
  rw [List.range_eq_range']
  rfl

end RustCrypto.ClimbBridge

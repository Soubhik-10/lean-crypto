module
public import RustCrypto.Signing.Full.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign

abbrev nativeBytes (bytes : List U8) := bytes.map fun b => UInt8.ofBitVec b.bv

theorem overwrite_layout {α : Type} (bytes payload : List α) (offset : Nat) (hroom : offset+payload.length ≤ bytes.length) :
    bytes.setSlice! offset payload = bytes.take offset ++ payload ++ bytes.drop (offset+payload.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (show payload.length ≤ bytes.length - offset by omega), List.take_length]

theorem overwrite_prefix {α : Type} (bytes payload : List α) (offset : Nat) (hroom : offset+payload.length ≤ bytes.length) :
    (bytes.setSlice! offset payload).take (offset+payload.length) = bytes.take offset ++ payload := by
  rw [overwrite_layout bytes payload offset hroom]
  simp (disch := omega) [List.take_append]

theorem overwrite_pair {α : Type} (bytes first second : List α) (hsize : bytes.length = first.length+second.length) :
    (bytes.setSlice! 0 first).setSlice! first.length second = first ++ second := by
  rw [overwrite_layout bytes first 0 (by omega)]
  simp only [List.take_zero,List.nil_append,Nat.zero_add]
  rw [overwrite_layout (first ++ bytes.drop first.length) second first.length (by simp only [List.length_append,List.length_drop]; omega)]
  simp only [List.take_append,List.take_length,Nat.sub_self,List.take_zero,List.append_nil,List.drop_append,List.drop_eq_nil_iff.mpr (show first.length ≤ first.length+second.length by omega),
    List.nil_append,Nat.add_sub_cancel_left,List.drop_drop]
  have hd : bytes.drop (first.length+second.length) = [] := List.drop_eq_nil_iff.mpr (by omega)
  simp only [hd,List.append_nil]

end RustCrypto.FullSign

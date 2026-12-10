module
public import RustCrypto.Wots.Recovery.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover

theorem digit_relation_of_values (digits : Digits) (word : Sphincs.Encoding)
    (hvalues : digits.val.map UScalar.val = List.ofFn fun i => (word i).val) : digitRelation digits word := by
  intro i
  have hi : i.val < digits.val.length := by
    have hb : i.val < 72 := i.isLt
    scalar_tac
  have h := congrArg (fun xs : List Nat => xs[i.val]!) hvalues
  rw [getElem!_pos _ i.val (by simpa only [List.length_map] using hi),
    getElem!_pos _ i.val (by simp)] at h
  rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ i.val hi]
  simpa only [List.getElem_map, List.getElem_ofFn] using h

end RustCrypto.WotsRecover

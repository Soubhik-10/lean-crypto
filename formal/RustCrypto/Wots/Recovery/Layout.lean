module
public import RustCrypto.Wots.Recovery.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover

theorem digit_relation_of_values (digits : Digits) (word : List Nat)
    (hvalues : digits.val.map UScalar.val = word) : digitRelation digits word := by
  subst word
  intro i
  have hi : i.val < digits.val.length := by simp
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos digits.val i.val hi,
    ← List.getElem_eq_getD (h := by simp) 0,List.getElem_map]

end RustCrypto.WotsRecover

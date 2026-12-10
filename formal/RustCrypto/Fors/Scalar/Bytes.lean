module
public import RustCrypto.Fors.Forest.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.WotsChain RustCrypto.Climb RustCrypto.ForsBatch

/-- The scalar reader and the indexed batch reader consume the same path for a full opening. -/
theorem recover_walk (opening : Aeneas.Std.Array U8 198#usize) (tail : List U8)
    (fuel level : Nat) (node : Node) (position : U32) (address : Address) (reader : Slice U8)
    (hbound : level+fuel = 10) (hread : reader.val = opening.val.drop (18*(level+1)) ++ tail) :
    let got := recover fuel level address reader position node
    let want := ForsBatch.walk opening fuel level position node address
    got.1 = some want.1 ∧ got.2.1 = want.2 ∧ got.2.2.val = tail := by
  have hopen : opening.val.length = 198 := opening.property
  induction fuel generalizing level node position address reader with
  | zero =>
    have hl : level = 10 := by omega
    simp only [ForsBatch.walk, recover, hread, hl]
    simp
  | succ fuel ih =>
    have hlevel : level+1 < 11 := by omega
    have havail : 18 ≤ (opening.val.drop (18*(level+1))).length := by
      rw [List.length_drop,hopen]
      omega
    have hroom : 18 ≤ reader.val.length := by rw [hread,List.length_append]; omega
    have heq : RustParser.readPrefix 18#usize reader hroom = readNode opening (level+1) := by
      apply Aeneas.Std.Array.ext
      rw [readNode_eq _ _ hlevel, nodeAt_val]
      simp only [RustParser.readPrefix, Aeneas.Std.Array.from_val, show (18#usize).val = 18 by rfl]
      rw [hread, List.take_append_of_le_length havail]
      rfl
    have htail : (RustParser.readSuffix 18#usize reader).val = opening.val.drop (18*(level+2)) ++ tail := by
      simp only [RustParser.readSuffix, Slice.from_val, show (18#usize).val = 18 by rfl]
      rw [hread, List.drop_append_of_le_length havail, List.drop_drop]
      congr 2
    simp only [recover, dite_eq_left hroom, ForsBatch.walk, heq]
    exact ih (level+1) _ _ _ _ (by omega) htail

theorem opening_first (reader : Slice U8) (h : 198 ≤ reader.val.length) :
    RustParser.readPrefix 18#usize reader (by scalar_tac) = readNode (ForsForest.openingAt reader.val 0) 0 := by
  apply Aeneas.Std.Array.ext
  rw [readNode_eq _ _ (by decide), nodeAt_val]
  simp only [RustParser.readPrefix, Aeneas.Std.Array.from_val, openingNode, Nat.mul_zero, List.drop_zero,
    ForsForest.openingAt_val reader.val 0 (by omega), List.take_take]
  rfl

theorem opening_tail (reader : Slice U8) (h : 198 ≤ reader.val.length) :
    (RustParser.readSuffix 18#usize reader).val =
      (ForsForest.openingAt reader.val 0).val.drop 18 ++ reader.val.drop 198 := by
  rw [ForsForest.openingAt_val reader.val 0 (by omega), List.drop_zero]
  simp only [RustParser.readSuffix, Slice.from_val, show (18#usize).val = 18 by rfl]
  rw [← List.drop_append_of_le_length (l₁ := reader.val.take 198) (by simp; omega),
    List.take_append_drop]

end RustCrypto.ForsScalar

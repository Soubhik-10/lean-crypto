module
public import RustCrypto.Tree.ClimbBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ClimbBridge
open RustCrypto.WotsChain RustCrypto.Climb RustCrypto.TweakableBridge

set_option maxHeartbeats 500000

/-- Failed climbs preserve the tree address and leave the incomplete sibling in the reader. -/
theorem recover_key_failure (fuel level : Nat) (address : Address) (reader : Slice U8)
    (position : U32) (node : Node) (hshort : reader.val.length < 18*fuel) :
    let out := recover fuel level address reader position node
    out.1 = none ∧ out.2.2.val = reader.val.drop (18*(reader.val.length/18)) ∧
      out.2.1.val.take 27 = address.val.take 27 := by
  induction fuel generalizing level address reader position node with
  | zero => omega
  | succ fuel ih =>
    let a := positioned address (stepWord (level+1)) (halfPosition position)
    have ha : a.val.take 27 = address.val.take 27 := by
      simp [a, positioned, List.take_append, List.take_take]
    by_cases hread : 18 ≤ reader.val.length
    · let next := parentStep a position node (RustParser.readPrefix 18#usize reader hread)
      let r := RustParser.readSuffix 18#usize reader
      have hr : r.val = reader.val.drop 18 := by simp only [r, RustParser.readSuffix, Slice.from_val]; rfl
      have hlen : r.val.length = reader.val.length-18 := by rw [hr,List.length_drop]
      have hn : next.2.val.take 27 = a.val.take 27 := by
        simp only [next, parentStep, Aeneas.Std.Array.from_val, parentBytes, parent_input_layout]
        simp [List.take_append,List.take_take]
      have hdrop : r.val.drop (18*(r.val.length/18)) = reader.val.drop (18*(reader.val.length/18)) := by
        rw [hr, List.drop_drop, List.length_drop]
        exact congrArg (fun k => reader.val.drop k) (by omega)
      rcases ih (level+1) next.2 r (halfPosition position) next.1 (by omega) with ⟨ho,hr',ha'⟩
      simp only [recover, dite_eq_left hread]
      exact ⟨ho, hr'.trans hdrop, ha'.trans (hn.trans ha)⟩
    · simp only [recover, dite_eq_right hread]
      have hz : reader.val.length / 18 = 0 := by omega
      exact ⟨True.intro, by simp [hz], ha⟩

@[step] theorem climb_key_short_spec (address : Address) (reader : Slice U8) (position height : U32)
    (node : Node) (hshort : reader.val.length < 18*height.val) :
    lean_sphincs.tree.climb address reader position height node ⦃ out =>
      out.1 = none ∧ out.2.2.val = reader.val.drop (18*(reader.val.length/18)) ∧
      out.2.1.val.take 27 = address.val.take 27 ⦄ := by
  apply WP.spec_mono (climb_spec address reader position height node)
  rintro _ rfl
  exact recover_key_failure _ _ _ _ _ _ hshort

end RustCrypto.ClimbBridge

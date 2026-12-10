module
public import RustCrypto.Fors.Forest.Prefix
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.ForsScalar
open RustCrypto.WotsChain RustCrypto.ForsForest

theorem roots_before_succ (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (idx : Nat) (count : Nat) (hc : count < 16) :
    rootsBefore bytes digest seed idx (count+1) = rootsBefore bytes digest seed idx count ++
      recovered bytes digest seed idx ⟨count,hc⟩ := by
  unfold rootsBefore
  have bound : count < (recoveredRoots bytes digest seed idx).toList.length := by
    rw [Vector.length_toList]
    exact hc
  rw [List.take_succ_eq_append_getElem bound]
  simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil, id_eq, recoveredRoots,
    Vector.getElem_toList]
  apply congrArg (_ ++ ·)
  change (Vector.ofFn (recovered bytes digest seed idx) : Vector _ 16)[count] = _
  exact Vector.getElem_ofFn hc

end RustCrypto.ForsScalar

module

public import Dsa.Native.MlVerdict

@[expose] public section
namespace Dsa.Native.MlComposition
open MlVerdict

private def bounded (z : Int) (b : Nat) : Prop :=
  z % 8380417 ≤ b ∨ 8380417 ≤ z % 8380417 + b

private theorem bounded_add {x y : Int} {a b : Nat} (hx : bounded x a) (hy : bounded y b) :
    bounded (x + y) (a + b) := by
  unfold bounded at *
  rw [Int.add_emod]
  omega

private theorem signed_term (x y : Coeff) (b : Nat) (hx : Small x 1) (hy : Small y b) :
    bounded (x.val * y.val : Nat) b ∧ bounded (-(↑(x.val * y.val) : Int)) b := by
  unfold Small at hx hy
  unfold bounded
  have casesX : x.val = 0 ∨ x.val = 1 ∨ x.val = 8380416 := by omega
  rcases casesX with h | h | h <;> rw [h] <;> omega

private theorem residue_small (z : Int) (b : Nat) (h : bounded z b) :
    Small ⟨(z % 8380417).toNat, by omega⟩ b := by
  unfold bounded at h
  dsimp only [Small]
  omega

/-- A nonzero challenge coefficient contributes at most eta, including
    the reduction of monomials of degree at least 256 with a minus sign. -/
theorem sparse_product (c s : Poly) (tau eta : Nat)
    (weight : ((List.finRange 256).filter fun j => c j != 0).length ≤ tau)
    (signs : ∀ j, Small (c j) 1) (small : ∀ j, Small (s j) eta) (i : Fin 256) :
    Small (mul c s i) (tau * eta) := by
  unfold mul
  apply residue_small
  generalize List.finRange 256 = js at weight ⊢
  induction js generalizing tau with
  | nil => exact Or.inl (Int.natCast_nonneg (tau * eta))
  | cons j js ih =>
    rw [List.map_cons, List.sum_cons]
    by_cases zero : c j = 0
    · simp [zero] at weight ⊢
      exact ih tau weight
    · simp [zero] at weight
      cases tau with
      | zero => omega
      | succ tau =>
        rw [Nat.succ_mul, Nat.add_comm (tau * eta) eta]
        apply bounded_add
        · dsimp only
          split
          · exact (signed_term _ _ _ (signs j) (small _)).1
          · exact (signed_term _ _ _ (signs j) (small _)).2
        · exact ih tau (by omega)

end Dsa.Native.MlComposition

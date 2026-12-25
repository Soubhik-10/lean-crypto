module

public import Dsa.Native.RustMl
public import Dsa.Native.MlArithmetic

@[expose] public section
namespace Dsa.Native.MlLink

open Dsa.Ml.Arithmetic

theorem canonical_reduces (x : Nat) (hx : x < 2 * q) :
    (RustMl.canonical (BitVec.ofNat 32 x - BitVec.ofNat 32 q)).toNat = x % q :=
  reduced_nat x hx

theorem center_correct (x : BitVec 32) (hx : x.toNat < q) :
    (RustMl.center x).toInt =
      (if x.toNat ≤ q / 2 then (x.toNat : Int) else (x.toNat : Int) - q) :=
  Dsa.Ml.Arithmetic.center_correct x hx

theorem add_correct (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (RustMl.addMod a b).toNat = (a.toNat + b.toNat) % q :=
  addMod_correct a b ha hb

private theorem mul_model (a b : BitVec 32) :
    RustMl.mulMod64 a b = Dsa.Ml.Arithmetic.mulMod64 a b := by
  unfold RustMl.mulMod64 Dsa.Ml.Arithmetic.mulMod64
  rw [show BitVec.ofNat 128 (2 ^ 46 / q) = 8396807 by decide]
  rfl

theorem mul_correct (a b : BitVec 32) (ha : a.toNat < q) (hb : b.toNat < q) :
    (RustMl.mulMod64 a b).toNat = (a.toNat * b.toNat) % q := by
  rw [mul_model]
  exact mulMod64_correct a b ha hb

private theorem divRem_model (modulus : Nat) (x : BitVec 32) :
    RustMl.divRem modulus x = Dsa.Ml.Arithmetic.divRem modulus x := by
  unfold RustMl.divRem Dsa.Ml.Arithmetic.divRem correctDivision
  rw [BitVec.mul_comm (BitVec.ofNat 32 (2 ^ 24 / modulus)) x]
  rfl

def DivisionCorrect (p : MlParams) : Prop :=
  ∀ x : BitVec 32, x.toNat < 2 ^ 24 →
    (RustMl.divRem (2 * p.gamma2) x).1.toNat = x.toNat / (2 * p.gamma2) ∧
    (RustMl.divRem (2 * p.gamma2) x).2.toNat = x.toNat % (2 * p.gamma2)

theorem divide44 (p : MlParams) (gamma : p.gamma2 = 95232) : DivisionCorrect p := by
  intro x hx
  rw [gamma, divRem_model]
  exact divRem44 x hx

theorem divide65 (p : MlParams) (gamma : p.gamma2 = 261888) : DivisionCorrect p := by
  intro x hx
  rw [gamma, divRem_model]
  exact divRem65 x hx

/- The output is an exclusive slice. Before any use of a split slice, a
   normal step leaves the caller's bytes alone. At a possible use allow an
   arbitrary new buffer. This overapproximates every retry and writer. -/
inductive Steps : Nat → List UInt8 → Nat → List UInt8 → Prop where
  | refl (i buf) : Steps i buf i buf
  | next {i j k before mid after} (edge : (i,j) ∈ RustMl.signEdges)
      (effect : i ∉ RustMl.signUses → mid = before)
      (rest : Steps j mid k after) : Steps i before k after

/-- An inductive invariant for arbitrary finite paths, including loop back-edges. -/
private theorem closed (region : Nat → Bool)
    (check : RustMl.signEdges.all (fun (i,j) => !region i || region j) = true)
    {i k before after} (path : Steps i before k after) :
    region i = true → region k = true := by
  induction path with
  | refl => exact id
  | next edge _ _ ih =>
    intro h
    apply ih
    have step := List.all_eq_true.mp check _ edge
    simpa [h] using step

-- Every block after a possible use of the output, including the use itself.
private def committed (i : Nat) : Bool :=
  i == 1 || (74 ≤ i && i ≤ 92) || (102 ≤ i && i ≤ 110) || (177 ≤ i && i ≤ 182)

private def failed (i : Nat) : Bool := [10, 101, 109, 110, 130].contains i

private theorem no_early_write {i k before after} (path : Steps i before k after)
    (err : k ∈ RustMl.signErrors) : after = before := by
  induction path with
  | refl => rfl
  | @next i j k before mid after edge effect rest ih =>
    rw [ih err]
    apply effect
    intro use
    have h := List.all_eq_true.mp (show RustMl.signUses.all committed = true by decide) i use
    have hj := closed committed (by decide) (Steps.next edge effect rest) h
    have hk := List.all_eq_true.mp (show RustMl.signErrors.all (fun n => !committed n) = true
      by decide) k err
    simp [hj] at hk

private theorem no_late_write {i k before after} (path : Steps i before k after)
    (h : failed i = true) : after = before := by
  induction path with
  | refl => rfl
  | @next i j k before mid after edge effect rest ih =>
    have hj := closed failed (by decide) (Steps.next edge effect (Steps.refl j mid)) h
    rw [ih hj]
    apply effect
    intro use
    have hi := List.all_eq_true.mp (show RustMl.signUses.all (fun n => !failed n) = true
      by decide) i use
    simp [h] at hi

/-- Any normal trace through either Err assignment preserves the entire
    caller buffer, both before the error and through the remaining drops. -/
theorem error_preserves_output {k before mid after} (err : k ∈ RustMl.signErrors)
    (prefixPath : Steps 0 before k mid) (suffixPath : Steps k mid 110 after) :
    after = before := by
  have h := List.all_eq_true.mp (show RustMl.signErrors.all failed = true by decide) k err
  exact (no_late_write suffixPath h).trans (no_early_write prefixPath err)

end Dsa.Native.MlLink

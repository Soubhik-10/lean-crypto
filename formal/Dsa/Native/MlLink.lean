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

end Dsa.Native.MlLink

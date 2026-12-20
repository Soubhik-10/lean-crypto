module

@[expose] public section
namespace Dsa.Native

/-- Values extracted from the native ML-DSA parameter initializers. -/
structure MlParams where
  gammaBits : Nat
  eta : Nat
  tau : Nat
  beta : Nat
  omega : Nat
  challengeBytes : Nat
  k : Nat
  ell : Nat
  publicBytes : Nat
  gamma2 : Nat
  deriving DecidableEq

/-- Values extracted from the native SHAKE SLH-DSA parameter initializers. -/
structure SlhParams where
  n : Nat
  layers : Nat
  xmssHeight : Nat
  forsTrees : Nat
  forsHeight : Nat
  deriving DecidableEq

namespace SlhParams

/-- Observable work sizes for the digest split and the signature layout. -/
def treeBits (p : SlhParams) : Nat := (p.layers - 1) * p.xmssHeight

def digestBytes (p : SlhParams) : Nat :=
  (p.forsTrees * p.forsHeight + 7) / 8 + (p.treeBits + 7) / 8 + (p.xmssHeight + 7) / 8

/-- All three additions to the signature length and the checked WOTS
constant fit a 32-bit usize. The digest fits the native 49-byte buffer,
and the tree/leaf masks and FORS indices stay in their word widths. -/
def Bounds (p : SlhParams) : Prop :=
  0 < p.treeBits ∧ p.treeBits ≤ 64 ∧ 0 < p.xmssHeight ∧ p.xmssHeight ≤ 14 ∧
  p.digestBytes ≤ 49 ∧ p.forsTrees ≤ 35 ∧ p.forsHeight ≤ 14 ∧
  p.forsTrees * 2 ^ p.forsHeight ≤ 2 ^ 32 ∧
  p.n + p.forsTrees * (p.forsHeight + 1) * p.n +
    p.layers * ((2 * p.n + 3) * p.n + p.xmssHeight * p.n) < 2 ^ 32

end SlhParams
end Dsa.Native

import Ecdsa.Rust

namespace Ecdsa

variable {F : Type} [Lean.Grind.CommRing F]

-- Affine coordinates (a,b) and (c,d) with Jacobian scales u and v.
-- This uses the slope relation directly, avoiding division in the group law.
theorem add_affine (a b c d u v l : F) (slope : l * (c-a) = d-b) :
    let (x,y,z,h,r) := Rust.add_distinct (a*u^2) (b*u^3) u (c*v^2) (d*v^3) v
    let ax := l^2 - a - c
    let ay := l * (a - ax) - b
    h = (c-a)*(u*v)^2 ∧ r = (d-b)*(u*v)^3 ∧ z = (c-a)*(u*v)^3 ∧
    x = ax*z^2 ∧ y = ay*z^3 := by
  have eq : d = l*(c-a)+b := by grind
  subst d
  dsimp only [Rust.add_distinct, Rust.add_distinctWith]
  constructor <;> grind

theorem double_affine (a b u l : F) (slope : l * (2*b) = 3*(a^2-1)) :
    let (x,y,z) := Rust.double (a*u^2) (b*u^3) u
    let ax := l^2 - 2*a
    let ay := l*(a-ax) - b
    z = 2*b*u^4 ∧ x = ax*z^2 ∧ y = ay*z^3 := by
  dsimp only [Rust.double, Rust.doubleWith]
  have alpha : (a*u^2-u^2)*(a*u^2+u^2) + (a*u^2-u^2)*(a*u^2+u^2) +
      (a*u^2-u^2)*(a*u^2+u^2) = l*(2*b)*u^4 := by rw [slope]; grind
  rw [alpha]
  constructor <;> grind

theorem double_infinity (x y z : F) (h : z = 0 ∨ y = 0) :
    (Rust.double x y z).2.2 = 0 := by
  dsimp only [Rust.double, Rust.doubleWith]
  grind

theorem addition_flags (a b c d u v : F) :
    let (_,_,_,h,r) := Rust.add_distinct (a*u^2) (b*u^3) u (c*v^2) (d*v^3) v
    h = (c-a)*(u*v)^2 ∧ r = (d-b)*(u*v)^3 := by
  dsimp only [Rust.add_distinct, Rust.add_distinctWith]
  grind

theorem to_affine (a b z iz : F) (inverse : z*iz = 1) :
    a*z^2*iz^2 = a ∧ b*z^3*iz^2*iz = b := by
  grind

theorem scaled_x (a x z iz : F) (inverse : z*iz = 1) :
    x = a*z^2 ↔ x*iz^2 = a := by
  constructor <;> intro h <;> grind

theorem finite_flags (a b c d u v i j : F) (hu : u*i = 1) (hv : v*j = 1) :
    let (_,_,_,h,r) := Rust.add_distinct (a*u^2) (b*u^3) u (c*v^2) (d*v^3) v
    (h = 0 ↔ a = c) ∧ (r = 0 ↔ b = d) := by
  obtain ⟨eq₁,eq₂⟩ := addition_flags a b c d u v
  dsimp only [Rust.add_distinct, Rust.add_distinctWith]
  dsimp only at eq₁ eq₂
  rw [eq₁, eq₂]
  constructor <;> constructor <;> intro h <;> grind

end Ecdsa

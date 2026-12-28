import Ecdsa.Tables

namespace Ecdsa.Tables

/-- Cross-multiplied affine equations. A witness is just a slope. -/
def step (p : Nat) (u v w : XY) (s : Nat) : Bool :=
  decide (w.1 < p ∧ w.2 < p ∧
    (if u = v then (2*u.2)%p ≠ 0 ∧ (s*(2*u.2)+3)%p = (3*u.1*u.1)%p
     else u.1 ≠ v.1 ∧ (s*v.1+u.2)%p = (s*u.1+v.2)%p) ∧
    (s*s)%p = (w.1+u.1+v.1)%p ∧ (w.2+u.2+s*w.1)%p = (s*u.1)%p)

/-- The curve group uses the tangent/chord law on finite points and
    round-trips their canonical coordinates through the field encoding. -/
structure Affine {G : Type} (A : Group G) (p : Nat) where
  read : XY → G
  recover : ∀ a u, A.coord a = some u → read u = a
  law : ∀ a b u v w s, A.coord a = some u → A.coord b = some v → step p u v w s →
    A.coord (A.add a b) = some w

def chain (p : Nat) (u goal : XY) : List (XY × Nat) → Bool
  | [] => u == goal
  | (v,s)::tail => step p u u v s && chain p v goal tail

variable {G : Type} {A : Group G} {p : Nat} (F : Affine A p)
include F

theorem chain_eq (g : G) (k : Nat) (u goal : XY) (xs : List (XY × Nat))
    (hu : A.coord (A.mul g k) = some u) (h : chain p u goal xs) :
    A.coord (A.mul g (k * 2^xs.length)) = some goal := by
  induction xs generalizing k u with
  | nil => simp_all [chain]
  | cons vs tail ih =>
    obtain ⟨v,s⟩ := vs
    simp only [chain, Bool.and_eq_true] at h
    have hv := F.law _ _ _ _ v s hu hu h.1
    rw [A.twice] at hv
    rw [List.length_cons, Nat.pow_succ, Nat.mul_comm (2^tail.length), ← Nat.mul_assoc,
      Nat.mul_comm k]
    exact ih _ _ hv h.2

structure Seven where
  a : XY
  b : XY
  c : XY
  d : XY
  e : XY
  f : XY
  h : XY

def checked (p rows : Nat) (u : XY) (t : Seven) (xs ys : List (XY × Nat))
    (s : Nat × Nat × Nat × Nat) : Bool :=
  t.a == u && xs.length == rows && ys.length == rows &&
  chain p t.a t.b xs && chain p t.b t.d ys &&
  step p t.a t.b t.c s.1 && step p t.a t.d t.e s.2.1 &&
  step p t.b t.d t.f s.2.2.1 && step p t.c t.d t.h s.2.2.2

/-- The table scanner starts at infinity, with Z set to one only for
    nonzero digits. Each update selects both coordinates together. -/
def pick (t : Seven) (digit : Nat) :=
  let points := [t.a,t.b,t.c,t.d,t.e,t.f,t.h]
  points.zipIdx.foldl (fun acc (x,i) => if digit = i+1 then x else acc) (0,0)

def scan (t : Seven) (digit : Nat) :=
  if digit = 0 then A.zero else F.read (pick t digit)

def bound (t : Seven) (g : G) (rows : Nat) : Prop :=
  ∀ d < 8, scan F t d = A.mul g (weight rows d)

include F in
theorem entry_coords {t : Seven} {g : G} {u : XY} {rows : Nat} {xs ys : List (XY × Nat)}
    {s : Nat × Nat × Nat × Nat} (hg : A.coord g = some u)
    (h : checked p rows u t xs ys s) : ∀ d < 8, A.coord (A.mul g (weight rows d)) =
      if d = 0 then none else some (pick t d) := by
  simp only [checked, Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨⟨ha,lx⟩,ly⟩,ab⟩,bd⟩,ac⟩,ae⟩,bf⟩,ch⟩ := h
  have a : A.coord (A.mul g 1) = some t.a := by simp [Group.mul, A.left, hg, ha]
  have b := chain_eq F g 1 _ _ _ a ab
  rw [Nat.one_mul, lx] at b
  have d := chain_eq F g _ _ _ _ b bd
  rw [ly, ← Nat.pow_add, ← Nat.two_mul] at d
  have c := F.law _ _ _ _ _ _ a b ac
  have e := F.law _ _ _ _ _ _ a d ae
  have f := F.law _ _ _ _ _ _ b d bf
  have h := F.law _ _ _ _ _ _ c d ch
  simp only [A.sum] at c e f h
  intro i hi
  rcases (show i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5 ∨ i=6 ∨ i=7 by omega) with
    rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  all_goals simp only [weight, Nat.reduceDiv, Nat.reduceMod, Nat.zero_add, Nat.mul_zero,
    Nat.mul_one, Nat.add_zero]
  · exact A.infinity
  · exact a
  · exact b
  · exact c
  · exact d
  · exact e
  · exact f
  · exact h

theorem entries {t : Seven} {g : G} {u : XY} {rows : Nat} {xs ys : List (XY × Nat)}
    {s : Nat × Nat × Nat × Nat} (hg : A.coord g = some u)
    (h : checked p rows u t xs ys s) : bound F t g rows := by
  intro d hd
  have coord := entry_coords F hg h d hd
  rw [scan]
  split
  next zero => rw [ite_eq_left zero] at coord; exact A.injective _ _ (A.infinity.trans coord.symm)
  next live => rw [ite_eq_right live] at coord; exact F.recover _ _ coord

def comb (t : Seven) (g : G) (rows : Nat) (ok : bound F t g rows) : Comb G rows where
  zero := A.zero
  double p := A.add p p
  add := A.branch true
  select := scan F t
  multiple := A.mul g
  identity := rfl
  twice := A.twice g
  plus n m := by rw [A.branch_add, A.sum]
  table := ok

end Ecdsa.Tables

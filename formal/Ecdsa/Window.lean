import Ecdsa.Point

namespace Ecdsa.Window

-- The pending pair holds a low bit index and an index into the odd table.
abbrev Slot := Nat × Nat

def choose (k i : Nat) (s : Slot) : Slot :=
  if i < s.1 ∧ bit k i ≠ 0 then oddWindow k i else s

def emit (i : Nat) (s : Slot) := if i = s.1 then 2*s.2+1 else 0

-- Above an unconsumed low bit we defer exactly one odd multiple.
def valid (k i acc : Nat) (s : Slot) : Prop :=
  s.2 < 8 ∧
  if s.1 < i then k / 2^s.1 = acc * 2^(i-s.1) + (2*s.2+1)
  else k / 2^i = acc

private theorem splitAt (k i j : Nat) (h : j ≤ i) :
    k / 2^j = (k / 2^i)*2^(i-j) + slice k j (i-j) := by
  have hdiv : k / 2^j / 2^(i-j) = k / 2^i := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_add, Nat.add_sub_of_le h]
  unfold slice
  rw [← hdiv, Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]

private theorem consume (k i acc : Nat) (s : Slot) (hl : s.1 ≤ i)
    (small : s.2 < 8) (h : k / 2^s.1 = acc * 2^(i+1-s.1) + (2*s.2+1)) :
    valid k i (2*acc + emit i s) s := by
  refine ⟨small, ?_⟩
  unfold emit
  rw [show i+1-s.1 = (i-s.1)+1 by omega, Nat.pow_succ] at h
  by_cases he : i = s.1
  · subst i
    simp only [Nat.sub_self, Nat.pow_zero] at h
    simpa [Nat.mul_comm] using h
  · rw [ite_eq_left (by omega : s.1 < i), ite_eq_right he, Nat.add_zero, h]
    ac_rfl

theorem step (k i acc : Nat) (s : Slot) (h : valid k (i+1) acc s) :
    let t := choose k i s
    valid k i (2*acc + emit i t) t := by
  obtain ⟨small, inv⟩ := h
  unfold choose
  by_cases pending : s.1 < i+1
  · rw [ite_eq_left pending] at inv
    rw [ite_eq_right (by omega : ¬ (i < s.1 ∧ bit k i ≠ 0))]
    exact consume _ _ _ _ (by omega) small inv
  rw [ite_eq_right pending] at inv
  have low : i < s.1 := by omega
  by_cases hb : bit k i = 0
  · have eq := splitAt k (i+1) i (by omega)
    rw [show i+1-i = 1 by omega, inv, show slice k i 1 = bit k i by rfl, hb] at eq
    simp [hb, valid, small, emit, Nat.ne_of_lt low, Nat.not_lt_of_ge (Nat.le_of_lt low)]
    simpa [Nat.mul_comm] using eq
  · have hbit : bit k i = 1 := by
      have hlt : bit k i < 2 := Nat.mod_lt _ (by decide)
      omega
    have o : (oddWindow k i).1 ≤ i ∧ (oddWindow k i).2 < 8 ∧
        slice k (oddWindow k i).1 (i-(oddWindow k i).1+1) = 2*(oddWindow k i).2+1 :=
      (odd_window k i hbit).2
    rw [ite_eq_left ⟨low,hb⟩]
    apply consume _ _ _ _ o.1 o.2.1
    have eq := splitAt k (i+1) (oddWindow k i).1 (by omega)
    rw [inv, show i+1-(oddWindow k i).1 = i-(oddWindow k i).1+1 by omega, o.2.2] at eq
    rw [show i+1-(oddWindow k i).1 = i-(oddWindow k i).1+1 by omega]
    exact eq

/-- The pair of public point tables is filled with P,3P,...,15P.
    The assumptions below state their action on the interpreted accumulator. -/
structure Tables (G : Type) where
  zero : G
  pair : Nat → Nat → G
  double : G → G
  addA : G → Nat → G
  addB : G → Nat → G
  start : zero = pair 0 0
  twice : ∀ a b, double (pair a b) = pair (2*a) (2*b)
  plusA : ∀ a b j, j < 8 → addA (pair a b) j = pair (a+(2*j+1)) b
  plusB : ∀ a b j, j < 8 → addB (pair a b) j = pair a (b+(2*j+1))

variable {G : Type} (tab : Tables G) (a b : Nat)

def run : Nat → Slot → Slot → G → G
  | 0, _, _, p => p
  | i+1, sa, sb, p =>
    let u := choose a i sa
    let v := choose b i sb
    let p := tab.double p
    let p := if i = u.1 then tab.addA p u.2 else p
    let p := if i = v.1 then tab.addB p v.2 else p
    run i u v p

theorem run_correct (n x y : Nat) (sa sb : Slot)
    (ha : valid a n x sa) (hb : valid b n y sb) :
    run tab a b n sa sb (tab.pair x y) = tab.pair a b := by
  induction n generalizing x y sa sb with
  | zero =>
    simp [valid] at ha hb
    rw [run, ha.2, hb.2]
  | succ i ih =>
    have va := step a i x sa ha
    have vb := step b i y sb hb
    rw [run, tab.twice]
    apply Eq.trans _ (ih _ _ _ _ va vb)
    apply congrArg (run tab a b i (choose a i sa) (choose b i sb))
    have ja : (choose a i sa).2 < 8 := va.1
    have jb : (choose b i sb).2 < 8 := vb.1
    unfold emit
    split <;> split <;> simp only [tab.plusA _ _ _ ja, tab.plusB _ _ _ jb, Nat.add_zero]

theorem mul_add_public (bits : Nat) (ha : a < 2^bits) (hb : b < 2^bits) :
    run tab a b bits (bits,0) (bits,0) tab.zero = tab.pair a b := by
  rw [tab.start]
  exact run_correct _ _ _ _ _ _ _ _ (by simp [valid, Nat.div_eq_of_lt ha])
    (by simp [valid, Nat.div_eq_of_lt hb])

end Ecdsa.Window

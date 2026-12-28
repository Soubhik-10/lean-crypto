import Std

namespace Ecdsa

/-- The bit at offset i and the n-bit slice starting there. -/
def slice (k i n : Nat) := k / 2^i % 2^n

def bit (k i : Nat) := k / 2^i % 2

private theorem bit_lt (k i : Nat) : bit k i < 2 := Nat.mod_lt _ (by decide)

private theorem slice_step (k i n : Nat) :
    slice k i (n+1) = bit k i + 2 * slice k (i+1) n := by
  unfold slice bit
  rw [Nat.pow_succ, Nat.mul_comm (2^n), Nat.mod_mul, Nat.pow_succ, ← Nat.div_div_eq_div_mul]

/-- The three columns read with strides of exactly rows bits. -/
def digit (k rows i : Nat) :=
  bit k i ||| (bit k (i+rows) <<< 1) ||| (bit k (i+2*rows) <<< 2)

def weight (rows d : Nat) := d % 2 + 2^rows * (d / 2 % 2) + 2^(2*rows) * (d / 4)

private theorem digit_bits {a b c : Nat} (ha : a < 2) (hb : b < 2) (hc : c < 2) :
    let d := a ||| (b <<< 1) ||| (c <<< 2)
    d < 8 ∧ d % 2 = a ∧ d / 2 % 2 = b ∧ d / 4 = c := by
  rcases (show a = 0 ∨ a = 1 by omega) with rfl|rfl <;>
    rcases (show b = 0 ∨ b = 1 by omega) with rfl|rfl <;>
    rcases (show c = 0 ∨ c = 1 by omega) with rfl|rfl <;> decide

theorem digit_lt (k rows i : Nat) : digit k rows i < 8 :=
  (digit_bits (bit_lt k i) (bit_lt k (i+rows)) (bit_lt k (i+2*rows))).1

/-- A functional contract on the multiples of G only. It leaves projective
    arithmetic and the seven concrete precomputed points to the backend. -/
structure Comb (P : Type) (rows : Nat) where
  zero : P
  double : P → P
  add : P → P → P
  select : Nat → P
  multiple : Nat → P
  identity : zero = multiple 0
  twice : ∀ n, double (multiple n) = multiple (2*n)
  plus : ∀ n m, add (multiple n) (multiple m) = multiple (n+m)
  table : ∀ d < 8, select d = multiple (weight rows d)

variable {P : Type} {rows : Nat}

/-- The higher rows run first, as in Curve::mul_generator. -/
def combRows (c : Comb P rows) (k : Nat) : Nat → Nat → P
  | 0, _ => c.zero
  | n+1, i => c.add (c.double (combRows c k n (i+1))) (c.select (digit k rows i))

theorem comb_columns (c : Comb P rows) (k n i : Nat) :
    combRows c k n i = c.multiple (slice k i n + 2^rows * slice k (i+rows) n +
      2^(2*rows) * slice k (i+2*rows) n) := by
  induction n generalizing i with
  | zero => simp [combRows, c.identity, slice, Nat.mod_one]
  | succ n ih =>
    obtain ⟨hd,h0,h1,h2⟩ := digit_bits (bit_lt k i) (bit_lt k (i+rows)) (bit_lt k (i+2*rows))
    rw [combRows, ih, c.twice, c.table (digit k rows i) hd, c.plus]
    unfold weight digit
    rw [h0, h1, h2, slice_step, slice_step k (i+rows), slice_step k (i+2*rows)]
    congr 1
    rw [show i+1+rows = i+rows+1 by omega, show i+1+2*rows = i+2*rows+1 by omega]
    simp only [Nat.mul_add]
    ac_rfl

theorem mul_generator (bits k : Nat) (hk : k < 2^bits) (c : Comb P ((bits+2)/3)) :
    combRows c k ((bits+2)/3) 0 = c.multiple k := by
  let r := (bits+2)/3
  have bound : k < 2^(r+(r+r)) :=
    Nat.lt_of_lt_of_le hk (Nat.pow_le_pow_right (by decide) (by unfold r; omega))
  have assembled := Nat.mod_eq_of_lt bound
  rw [Nat.pow_add, Nat.mod_mul, Nat.pow_add, Nat.mod_mul (x := k / 2^r),
    Nat.div_div_eq_div_mul, ← Nat.pow_add] at assembled
  rw [comb_columns]
  congr 1
  simp only [slice, Nat.pow_zero, Nat.div_one, Nat.zero_add, Nat.two_mul]
  change k % 2^r + 2^r * (k / 2^r % 2^r) + 2^(r+r) * (k / 2^(r+r) % 2^r) = k
  rw [Nat.mul_add, ← Nat.mul_assoc, ← Nat.pow_add, ← Nat.add_assoc] at assembled
  exact assembled

/-- Scan from the lowest candidate to the known set bit at the top. -/
def firstSet (k i : Nat) : Nat → Nat
  | 0 => i
  | n+1 => if bit k i = 0 then firstSet k (i+1) n else i

private theorem firstSet_found (k i n : Nat) (h : bit k (i+n) = 1) :
    i ≤ firstSet k i n ∧ firstSet k i n ≤ i+n ∧ bit k (firstSet k i n) = 1 := by
  induction n generalizing i with
  | zero => simpa [firstSet] using h
  | succ n ih =>
    rw [firstSet]
    split
    · have step := ih (i+1) (by rwa [show i+1+n = i+(n+1) by omega])
      omega
    · have := bit_lt k i
      omega

def oddWindow (k top : Nat) :=
  let start := top-3
  let lo := firstSet k start (top-start)
  (lo, slice k lo (top-lo+1) / 2)

theorem odd_window (k top : Nat) (h : bit k top = 1) :
    let (lo,j) := oddWindow k top
    top-3 ≤ lo ∧ lo ≤ top ∧ j < 8 ∧ slice k lo (top-lo+1) = 2*j+1 := by
  let lo := firstSet k (top-3) (top-(top-3))
  have bound : top-3 ≤ lo ∧ lo ≤ top ∧ bit k lo = 1 := by
    have eq : top-3+(top-(top-3)) = top := by omega
    have r := firstSet_found k (top-3) (top-(top-3)) (by rwa [eq])
    rwa [eq] at r
  have size : slice k lo (top-lo+1) < 16 :=
    Nat.lt_of_lt_of_le (Nat.mod_lt _ (Nat.two_pow_pos _))
       (show 2^(top-lo+1) ≤ 2^4 from Nat.pow_le_pow_right (by decide) (by omega))
  dsimp only [oddWindow]
  have odd := slice_step k lo (top-lo)
  dsimp only [lo] at size odd bound
  omega

/-- One table in Point::mul_add_public, filled by adding 2P each time. -/
def oddMultiple (add : P → P → P) (p twice : P) : Nat → P
  | 0 => p
  | j+1 => add (oddMultiple add p twice j) twice

theorem odd_multiple (add : P → P → P) (multiple : Nat → P)
    (plus : ∀ n, add (multiple n) (multiple 2) = multiple (n+2))
    (k top : Nat) (h : bit k top = 1) :
    let (lo,j) := oddWindow k top
    j < 8 ∧ oddMultiple add (multiple 1) (multiple 2) j =
      multiple (slice k lo (top-lo+1)) := by
  have tab (j : Nat) : oddMultiple add (multiple 1) (multiple 2) j = multiple (2*j+1) := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [oddMultiple, ih, plus]
      congr 1
  obtain ⟨_,_,inRange,value⟩ := odd_window k top h
  exact ⟨inRange, (tab _).trans (congrArg multiple value.symm)⟩

/-- The conditional assignments in Point::add, applied to the generic
    candidate, and the early-return order in Point::add_public. -/
def secretSelect (p q zero generic doubled : P) (x y zp zq : Bool) :=
  let r := if x && y then doubled else generic
  let r := if x && !y then zero else r
  let r := if zp then q else r
  if zq then p else r

def publicSelect (p q zero generic doubled : P) (x y zp zq : Bool) :=
  if zp then q else if zq then p else if !x then generic else if y then doubled else zero

/-- When both inputs are infinity the two paths may return different
    representatives. Their interpreted points must agree. -/
theorem exceptional_add {G : Type} (read : P → G) (p q zero generic doubled : P)
    (x y zp zq : Bool) (hp : zp → read p = read zero) (hq : zq → read q = read zero) :
    read (secretSelect p q zero generic doubled x y zp zq) =
    read (publicSelect p q zero generic doubled x y zp zq) := by
  cases zp <;> cases zq <;> cases x <;> cases y <;>
    simp_all [secretSelect, publicSelect]

end Ecdsa

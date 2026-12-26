import Ecdsa.Common

namespace Ecdsa.Indexed

abbrev B := 2^64

def limb (t i : Nat) := t / B^i % B

theorem limb_lt (t i : Nat) : limb t i < B := Nat.mod_lt _ (by decide)

theorem split (t i : Nat) : t / B^i = limb t i + B * (t / B^(i+1)) := by
  rw [limb, Nat.pow_succ, ← Nat.div_div_eq_div_mul, Nat.mod_add_div]

theorem low_step (t i : Nat) : t % B^(i+1) = t % B^i + B^i * limb t i := by
  rw [Nat.pow_succ, Nat.mod_mul, limb]

/-- A buffer represented by its little-endian digits. Replace only digit i,
    retaining both the lower prefix and the higher suffix. -/
def write (t i d : Nat) := t % B^i + B^i*d + B^(i+1)*(t / B^(i+1))

theorem write_fits {t i n d : Nat} (h : t < B^n) (hi : i < n) (hd : d < B) :
    write t i d < B^n := by
  have a := Nat.mod_lt t (show 0 < B^i by exact Nat.pow_pos (by decide))
  have b := Nat.mul_le_mul_left (B^i) (show d + 1 ≤ B from hd)
  rw [Nat.mul_succ, ← Nat.pow_succ] at b
  change B^i*d + B^i ≤ B^(i+1) at b
  change i+1 ≤ n at hi
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hi
  rw [Nat.pow_add] at h ⊢
  have q := (Nat.div_lt_iff_lt_mul (show 0 < B^(i+1) by exact Nat.pow_pos (by decide))).mpr
    (show t < B^k * B^(i+1) by rwa [Nat.mul_comm])
  have bound := Nat.mul_le_mul_left (B^(i+1)) (show t / B^(i+1) + 1 ≤ B^k from q)
  rw [Nat.mul_succ] at bound
  unfold write
  omega

theorem write_carry (t i x : Nat) :
    let v := limb t i + x
    write t i (v%B) + B^(i+1)*(v/B) = t + B^i*x := by
  have same := Nat.mod_add_div t (B^(i+1))
  rw [low_step] at same
  dsimp only [write]
  rw [Nat.add_right_comm _ (B^(i+1)*_), Nat.add_assoc (t % _), Nat.pow_succ,
    Nat.mul_assoc, Nat.mul_assoc, ← Nat.mul_add, Nat.mod_add_div, Nat.mul_add]
  rw [Nat.pow_succ, Nat.mul_assoc] at same
  omega

/-- A row of multiply-accumulates at i+j. Taking a = 0 also describes
    carry propagation through an arbitrary suffix of the same buffer. -/
def scan (i a b t carry : Nat) : Nat → Nat × Nat
  | 0 => (t, carry)
  | j+1 =>
    let (z,c) := scan i a b t carry j
    let w := limb z (i+j) + (a * limb b j + c)
    (write z (i+j) (w%B), w/B)

theorem scan_eq (i a b t c j : Nat) :
    let row := scan i a b t c j
    row.1 + B^(i+j)*row.2 = t + B^i*(a*(b % B^j) + c) := by
  induction j with
  | zero => simp [scan, Nat.mod_one]
  | succ j ih =>
    dsimp only at ih
    simp only [scan, Nat.add_succ, write_carry, low_step b j]
    rw [Nat.mul_add a, Nat.add_right_comm _ _ c, Nat.mul_add (B^i), ← Nat.add_assoc, ← ih,
      Nat.add_assoc, Nat.mul_add (B^(i+j)), Nat.pow_add]
    ac_rfl

theorem scan_bounds {i a t c n j : Nat} (b : Nat) (ha : a < B) (hc : c < B)
    (ht : t < B^n) (hj : i+j ≤ n) :
    (scan i a b t c j).1 < B^n ∧ (scan i a b t c j).2 < B := by
  induction j with
  | zero => exact ⟨ht,hc⟩
  | succ j ih =>
    obtain ⟨fit, carry⟩ := ih (by omega)
    have h := (mac a (limb b j) (limb (scan i a b t c j).1 (i+j)) _ ha (limb_lt _ _)
      (limb_lt _ _) carry).2.1
    rw [Nat.add_comm (a * _), Nat.add_assoc] at h
    exact ⟨write_fits fit (by omega : i+j < n) (Nat.mod_lt _ (by decide)), h⟩

/-- The previous row ends below i+n. Hence the final store writes a fresh word. -/
def row (i n a b t : Nat) :=
  let (z,c) := scan i a b t 0 n
  write z (i+n) c

theorem row_eq {i n a b t : Nat} (fit : t < B^(i+n)) (ha : a < B) (hb : b < B^n) :
    row i n a b t = t + B^i*(a*b) ∧ row i n a b t < B^(i+n+1) := by
  obtain ⟨z,c⟩ := scan_bounds b ha (by decide : 0 < B) fit (Nat.le_refl _)
  have eq := scan_eq i a b t 0 n
  simp only [Nat.mod_eq_of_lt hb, Nat.add_zero] at eq
  have lt := Nat.lt_of_lt_of_le z (Nat.pow_le_pow_right (by decide : 0 < B) (Nat.le_succ _))
  refine ⟨?_,write_fits lt (Nat.lt_succ_self _) c⟩
  simp only [row, write, Nat.mod_eq_of_lt z, Nat.div_eq_of_lt lt, Nat.mul_zero, Nat.add_zero]
  exact eq

/-- k = 0 in mul and k = i+1 in square. -/
def rows (tri : Bool) (n a b : Nat) : Nat → Nat
  | 0 => 0
  | i+1 =>
    let k := if tri then i+1 else 0
    row (i+k) (n-k) (limb a i) (b / B^k) (rows tri n a b i)

theorem rows_step (tri : Bool) (n a b i : Nat) (hb : b < B^n) (hi : i < n)
    (fit : rows tri n a b i < B^(i+n)) :
    let k := if tri then i+1 else 0
    rows tri n a b (i+1) = rows tri n a b i + B^(i+k)*(limb a i * (b / B^k)) ∧
      rows tri n a b (i+1) < B^(i+1+n) := by
  let k := if tri then i+1 else 0
  have le : k ≤ n := by unfold k; split <;> omega
  have tail : b / B^k < B^(n-k) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < B)), ← Nat.pow_add,
      Nat.sub_add_cancel le]
    exact hb
  rw [show i+1+n = (i+k)+(n-k)+1 by omega]
  exact row_eq (by rw [show i+k+(n-k) = i+n by omega]; exact fit) (limb_lt _ _) tail

theorem rows_bound (tri : Bool) (n a b i : Nat) (hb : b < B^n) (hi : i ≤ n) :
    rows tri n a b i < B^(i+n) := by
  induction i with
  | zero => exact Nat.pow_pos (by decide)
  | succ i ih => exact (rows_step _ _ _ _ _ hb hi (ih (by omega))).2

theorem partial_product (n a b i : Nat) (hb : b < B^n) (hi : i ≤ n) :
    rows false n a b i = (a % B^i) * b := by
  induction i with
  | zero => simp [rows, Nat.mod_one]
  | succ i ih =>
    have s := (rows_step false n a b i hb hi (rows_bound _ _ _ _ _ hb (by omega))).1
    simp only [s, low_step, Bool.false_eq_true, ↓reduceIte, Nat.add_zero, Nat.pow_zero,
      Nat.div_one, ih (by omega), Nat.add_mul, Nat.mul_assoc]

theorem product (n a b : Nat) (ha : a < B^n) (hb : b < B^n) : rows false n a b n = a*b := by
  rw [partial_product _ _ _ _ hb (Nat.le_refl _), Nat.mod_eq_of_lt ha]

def diagonal (a : Nat) : Nat → Nat
  | 0 => 0
  | i+1 => diagonal a i + B^(2*i)*(limb a i)^2

theorem cross_terms (n a i : Nat) (ha : a < B^n) (hi : i ≤ n) :
    2 * rows true n a a i + diagonal a i + B^(2*i)*(a / B^i)^2 = a^2 := by
  induction i with
  | zero => simp [rows, diagonal]
  | succ i ih =>
    have s := (rows_step true n a a i ha hi (rows_bound _ _ _ _ _ ha (by omega))).1
    rw [s, diagonal, ← ih (by omega), split a i]
    simp only [↓reduceIte, show i+(i+1) = 2*i+1 by omega,
      show 2*(i+1) = (2*i+1)+1 by omega, Nat.pow_succ]
    grind

/-- Double the cross terms in place. Each incoming bit occupies the
    vacated low position and the outgoing bit came from position 63. -/
def twice (t : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let (z,c) := twice t i
    let d := limb t i
    (z + B^i*((2*d % B) ||| c), d / 2^63)

theorem twice_eq (t i : Nat) :
    (twice t i).1 + B^i*(twice t i).2 = 2*(t % B^i) ∧ (twice t i).2 < 2 := by
  induction i with
  | zero => simp [twice, Nat.mod_one]
  | succ i ih =>
    have d := limb_lt t i
    have e : ((2*limb t i % B) ||| (twice t i).2) + B * (limb t i / 2^63) =
        2*limb t i + (twice t i).2 := by
      rw [show 2*limb t i % B = 2^1*(limb t i % 2^63) by unfold B; omega,
        ← Nat.two_pow_add_eq_or_of_lt (show (twice t i).2 < 2^1 from ih.2)]
      unfold B
      omega
    rw [low_step t i]
    simp only [twice, Nat.pow_succ B i]
    rw [Nat.add_assoc, Nat.mul_assoc (B^i) B, ← Nat.mul_add, e]
    constructor
    · rw [Nat.add_comm (2*_), Nat.mul_add, ← Nat.add_assoc, ih.1, Nat.mul_add 2,
        Nat.mul_left_comm]
    · unfold B at d
      omega

/-- The diagonal loop adds a limb square at the adjacent positions
    2*i, 2*i+1, carrying into the next pair. -/
def squares (t a : Nat) : Nat → Nat × Nat
  | 0 => (t,0)
  | i+1 =>
    let (z,c) := squares t a i
    let sq := (limb a i)^2
    let lo := limb z (2*i) + (sq % B + c)
    let z := write z (2*i) (lo%B)
    let hi := limb z (2*i+1) + (sq / B + lo / B)
    (write z (2*i+1) (hi%B), hi / B)

theorem squares_eq (t a i : Nat) :
    (squares t a i).1 + B^(2*i)*(squares t a i).2 = t + diagonal a i := by
  induction i with
  | zero => simp [squares, diagonal]
  | succ i ih =>
    rw [show 2*(i+1) = 2*i+1+1 by omega]
    simp only [squares, write_carry, diagonal]
    rw [Nat.mul_add (B^(2*i+1)), Nat.add_comm (B^(2*i+1)*_), ← Nat.add_assoc, write_carry,
      Nat.pow_succ B (2*i), Nat.mul_assoc (B^(2*i)) B,
      Nat.add_comm (_ % B), Nat.mul_add, ← Nat.add_assoc, ih, Nat.add_assoc,
      ← Nat.mul_add, Nat.mod_add_div, Nat.add_assoc]

theorem exact_sum (u c n v : Nat) (hu : u + B^n*c = v) (hv : v < B^n) : u = v := by
  by_cases hc : c = 0
  · simpa [hc] using hu
  · have := Nat.mul_le_mul_left (B^n) (show 1 ≤ c by omega)
    omega

def squareBuffer (n a : Nat) :=
  (squares (twice (rows true n a a n) (2*n)).1 a n).1

theorem square_buffer (n a : Nat) (ha : a < B^n) : squareBuffer n a = a*a := by
  have cross := cross_terms n a n ha (Nat.le_refl _)
  rw [Nat.div_eq_of_lt ha, Nat.pow_two 0, Nat.mul_zero, Nat.add_zero, Nat.pow_two] at cross
  have bound : a*a < B^(2*n) := by
    rw [Nat.two_mul, Nat.pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt ha ha
  have fits := rows_bound true n a a n ha (Nat.le_refl _)
  rw [← Nat.two_mul] at fits
  have dbl := (twice_eq (rows true n a a n) (2*n)).1
  rw [Nat.mod_eq_of_lt fits] at dbl
  unfold squareBuffer
  rw [exact_sum _ _ _ _ dbl (by omega)]
  exact exact_sum _ _ _ _ ((squares_eq _ _ _).trans cross) bound

theorem indices (n i j : Nat) (width : n ≤ 9) (hi : i < n) (hj : j < n) :
    i+j < 2*n ∧ i+n < 2*n ∧ 2*i+1 < 2*n ∧ 2*n < 20 := by omega

theorem pair_bounds (x y z c : Nat) (hx : x < B) (hy : y < B) (hz : z < B) (hc : c ≤ 1) :
    let lo := y + (x^2 % B + c)
    let hi := z + (x^2 / B + lo/B)
    x^2 < 2^128 ∧ lo < 2^128 ∧ hi < 2^128 ∧ hi/B ≤ 1 := by
  have tight := Nat.mul_le_mul (show x ≤ B-1 by omega) (show x ≤ B-1 by omega)
  rw [← Nat.pow_two] at tight
  dsimp only
  unfold B at *
  omega

theorem add_words (n x y : Nat) (hx : x < B^n) (hy : y < B^n) :
    scan 0 1 y x 0 n = ((x+y) % B^n, (x+y) / B^n) := by
  have eq := scan_eq 0 1 y x 0 n
  have lim := (scan_bounds y (by decide : 1 < B) (by decide : 0 < B) hx
    (show 0+n ≤ n by omega)).1
  simp [Nat.mod_eq_of_lt hy] at eq
  rw [← eq, Nat.add_mul_mod_self_left, Nat.add_mul_div_left _ _ (Nat.pow_pos (by decide : 0 < B)),
    Nat.mod_eq_of_lt lim, Nat.div_eq_of_lt lim, Nat.zero_add]

def minus (x y : Nat) : Nat → Nat × Nat
  | 0 => (0,0)
  | i+1 =>
    let (z,b) := minus x y i
    let d := B + limb x i - limb y i - b
    (z + B^i*(d%B), 1-d/B)

theorem borrow_words (x y i : Nat) :
    (minus x y i).1 + y%B^i = x%B^i + B^i*(minus x y i).2 ∧
    (minus x y i).1 < B^i ∧ (minus x y i).2 ≤ 1 := by
  induction i with
  | zero => simp [minus, Nat.mod_one]
  | succ i ih =>
    let d := B + limb x i - limb y i - (minus x y i).2
    have eq : d%B + limb y i + (minus x y i).2 = limb x i + B*(1-d/B) :=
      (borrow _ _ _ (limb_lt _ _) (limb_lt _ _) ih.2.2).1
    rw [low_step y i, low_step x i]
    simp only [minus, Nat.pow_succ B i]
    refine ⟨?_,?_, Nat.sub_le _ _⟩
    · have term := congrArg (B^i * ·) eq
      simp only [Nat.mul_add, ← Nat.mul_assoc] at term
      change (minus x y i).1 + B^i*(d%B) + _ = x%B^i + _ + (B^i*B)*(1-d/B)
      omega
    · have lim := Nat.mul_le_mul_left (B^i) (show d%B+1 ≤ B from Nat.mod_lt _ (by decide))
      rw [Nat.mul_succ] at lim
      change (minus x y i).1 + B^i*(d%B) < B^i*B
      omega

theorem sub_words (n x y : Nat) (hx : x < B^n) (hy : y < B^n) :
    (minus x y n).1 = (B^n+x-y)%B^n ∧ ((minus x y n).2 = 1 ↔ x < y) := by
  obtain ⟨eq,lim,b⟩ := borrow_words x y n
  rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt hy] at eq
  rcases (show (minus x y n).2 = 0 ∨ (minus x y n).2 = 1 by omega) with h | h
  · rw [h,Nat.mul_zero] at eq
    rw [show B^n+x-y = x-y+B^n by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    omega
  · rw [h,Nat.mul_one] at eq
    rw [Nat.mod_eq_of_lt (by omega)]
    omega

end Ecdsa.Indexed

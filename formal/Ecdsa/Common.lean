import Ecdsa.Montgomery

namespace Ecdsa

def valid (n x : Nat) : Prop := x ≠ 0 ∧ x < n

def raw (w n len r s : Nat) : Prop :=
  len = 2 * w ∧ valid n r ∧ valid n s

theorem both_s {w n r s : Nat} (hr : valid n r) (hs : valid n s) :
    raw w n (2 * w) r s ∧ raw w n (2 * w) r (n - s) := by
  unfold raw valid at *
  omega

def sec1 (w p tag len x y : Nat) (onCurve recovered : Prop) : Prop :=
  (tag = 4 ∧ len = 1 + 2 * w ∧ x < p ∧ y < p ∧ onCurve) ∨
  ((tag = 2 ∨ tag = 3) ∧ len = 1 + w ∧ x < p ∧ recovered)

theorem sec1_reject {w p tag len x y : Nat} {onCurve recovered : Prop}
    (bad : tag < 2 ∨ 4 < tag ∨ p ≤ x ∨ (len ≠ 1 + w ∧ len ≠ 1 + 2 * w) ∨
      (tag = 4 ∧ (p ≤ y ∨ ¬ onCurve)) ∨ (tag ≠ 4 ∧ ¬ recovered)) :
    ¬ sec1 w p tag len x y onCurve recovered := by
  unfold sec1
  grind

-- Fixed-width big-endian representation, including leading zeros.
def encode (x : Nat) : Nat → List Nat
  | 0 => []
  | w + 1 => encode (x / 256) w ++ [x % 256]

def decode (bs : List Nat) := bs.foldl (fun a b => 256 * a + b) 0

theorem codec (w x : Nat) (h : x < 256 ^ w) :
    (encode x w).length = w ∧ decode (encode x w) = x := by
  induction w generalizing x with
  | zero =>
    simp only [Nat.pow_zero] at h
    have : x = 0 := by omega
    simp [this, encode, decode]
  | succ w ih =>
    rw [Nat.pow_succ] at h
    obtain ⟨len, val⟩ := ih (x / 256) ((Nat.div_lt_iff_lt_mul (by decide)).mpr h)
    unfold decode at val ⊢
    simp only [encode, List.length_append, List.length_cons, List.length_nil, len,
      List.foldl_append, val, List.foldl_cons, List.foldl_nil]
    exact ⟨trivial, by omega⟩

-- After decoding DER, place each unsigned magnitude at the right edge of
-- its own fixed-width field. The external reader reports malformed input
-- (including trailing data) as none.
def padMagnitude (w : Nat) (xs : List Nat) := List.replicate (w - xs.length) 0 ++ xs

def der (w n : Nat) (input : Option (List Nat × List Nat)) : Option (List Nat) := do
  let (r,s) ← input
  if w < r.length ∨ w < s.length then none else
    let bytes := padMagnitude w r ++ padMagnitude w s
    let x := decode (bytes.take w)
    let y := decode (bytes.drop w)
    if x = 0 ∨ n ≤ x ∨ y = 0 ∨ n ≤ y then none else some bytes

private theorem left_pad (w : Nat) (xs : List Nat) (h : xs.length ≤ w) :
    (padMagnitude w xs).length = w ∧ decode (padMagnitude w xs) = decode xs := by
  constructor
  · simp [padMagnitude, Nat.sub_add_cancel h]
  · unfold padMagnitude
    generalize w - xs.length = k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [List.replicate_succ, List.cons_append]
      exact ih

theorem der_accept (w n : Nat) (r s bytes : List Nat) :
    der w n (some (r,s)) = some bytes ↔
      r.length ≤ w ∧ s.length ≤ w ∧ valid n (decode r) ∧ valid n (decode s) ∧
      padMagnitude w r ++ padMagnitude w s = bytes := by
  by_cases hr : r.length ≤ w
  · by_cases hs : s.length ≤ w
    · obtain ⟨len, x⟩ := left_pad w r hr
      have y := (left_pad w s hs).2
      have take := List.take_left (l₁ := padMagnitude w r) (l₂ := padMagnitude w s)
      have drop := List.drop_left (l₁ := padMagnitude w r) (l₂ := padMagnitude w s)
      rw [len] at take drop
      simp [der, hr, hs, Nat.not_lt.mpr hr, Nat.not_lt.mpr hs, take, drop, x, y,
        valid, not_or, and_assoc]
    · simp [der, hs, Nat.lt_of_not_ge hs]
  · simp [der, hr, Nat.lt_of_not_ge hr]

private theorem restore (xs : List Nat) :
    padMagnitude xs.length (xs.dropWhile (· == 0)) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    by_cases empty : x = 0
    · subst x
      have bound := (List.dropWhile_sublist (l := xs) (· == 0)).length_le
      unfold padMagnitude at *
      simp only [List.dropWhile_cons, BEq.rfl, ↓reduceIte, List.length_cons]
      rw [show xs.length + 1 - (xs.dropWhile (· == 0)).length =
        xs.length - (xs.dropWhile (· == 0)).length + 1 by omega,
        List.replicate_succ, List.cons_append, ih]
    · simp [padMagnitude, empty]

/-- The DER library strips leading zeroes from nonzero unsigned magnitudes.
    Reconstruct the original fixed-width encoding, including all leading zeroes. -/
theorem der_roundtrip (w n : Nat) (r s : List Nat) (hr : r.length = w) (hs : s.length = w)
    (vr : valid n (decode r)) (vs : valid n (decode s)) :
    der w n (some (r.dropWhile (· == 0), s.dropWhile (· == 0))) = some (r ++ s) := by
  have part (xs : List Nat) (len : xs.length = w) :
      let mag := xs.dropWhile (· == 0)
      mag.length ≤ w ∧ decode mag = decode xs ∧ padMagnitude w mag = xs := by
    have restored := restore xs
    rw [len] at restored
    have h := (List.dropWhile_sublist (l := xs) (· == 0)).length_le
    rw [len] at h
    exact ⟨h,(left_pad _ _ h).2.symm.trans (congrArg decode restored),restored⟩
  obtain ⟨a,b,c⟩ := part r hr
  obtain ⟨d,e,f⟩ := part s hs
  rw [der_accept]
  exact ⟨a,d,b.symm ▸ vr,e.symm ▸ vs,by rw [c,f]⟩

theorem carry (x y c : Nat) (hx : x < 2^64) (hy : y < 2^64) (hc : c ≤ 1) :
    let t := x + y + c
    t % 2^64 + 2^64 * (t / 2^64) = t ∧ t / 2^64 ≤ 1 := by
  dsimp
  omega

theorem borrow (x y b : Nat) (hx : x < 2^64) (hy : y < 2^64) (hb : b ≤ 1) :
    let t := 2^64 + x - y - b
    t % 2^64 + y + b = x + 2^64 * (1 - t / 2^64) ∧
    (1 - t / 2^64 = 1 ↔ x < y + b) := by
  dsimp
  omega

theorem mac (x y z c : Nat) (hx : x < 2^64) (hy : y < 2^64)
    (hz : z < 2^64) (hc : c < 2^64) :
    let t := x * y + z + c
    t < 2^128 ∧ t / 2^64 < 2^64 ∧ t % 2^64 + 2^64 * (t / 2^64) = t := by
  dsimp
  have h := Nat.mul_le_mul (show x ≤ 2^64 - 1 by omega) (show y ≤ 2^64 - 1 by omega)
  omega

theorem once (x m : Nat) (h : x < 2 * m) :
    (if x < m then x else x - m) = x % m := by
  split
  · exact (Nat.mod_eq_of_lt ‹_›).symm
  · rw [Nat.mod_eq_sub_mod (show m ≤ x by omega), Nat.mod_eq_of_lt (show x - m < m by omega)]

-- The high word must participate in the conditional subtraction even when low < m.
def finish (radix m low high : Nat) : Nat :=
  if high ≠ 0 ∨ m ≤ low then (radix + low - m) % radix else low

theorem finish_correct {radix m low high : Nat} (hm : m < radix)
    (ht : high * radix + low < 2 * m) :
    finish radix m low high = (high * radix + low) % m := by
  have hh : high ≤ 1 := by
    apply Nat.le_of_not_gt
    intro h
    have := Nat.mul_le_mul_right radix (show 2 ≤ high by omega)
    omega
  rw [← once _ _ ht]
  unfold finish
  rcases Nat.eq_zero_or_pos high with h | h
  · subst high
    simp only [Nat.zero_mul, Nat.zero_add, ne_eq, not_true_eq_false, false_or]
    split
    · rw [show radix + low - m = (low - m) + radix by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (show low - m < radix by omega)]
      split <;> omega
    · split <;> omega
  · have e : high = 1 := by omega
    subst high
    rw [Nat.one_mul] at *
    rw [ite_eq_left (Or.inl (by decide)), Nat.mod_eq_of_lt (show radix + low - m < radix by omega)]
    split <;> omega

-- REDC invariant at the boundary after all cancellation limbs.
theorem redc {r m t q u : Nat} (hm : 0 < m) (ht : t < r * m)
    (hq : q < r) (h : u * r = t + q * m) :
    u < 2 * m ∧ (u % m * r) % m = t % m := by
  constructor
  · suffices u * r < 2 * m * r from Nat.lt_of_mul_lt_mul_right this
    have hq' := Nat.mul_lt_mul_of_pos_right hq hm
    rw [h, Nat.mul_assoc, Nat.mul_comm m r]
    omega
  · rw [Nat.mod_mul_mod, h, Nat.add_mul_mod_self_right]

-- Diagonal plus doubled cross terms, for an arbitrary list of limb contributions.
def square : List Nat → Nat
  | [] => 0
  | a :: rest => a*a + 2*(a*rest.sum) + square rest

theorem square_correct (xs : List Nat) : square xs = xs.sum * xs.sum := by
  induction xs with
  | nil => rfl
  | cons a rest ih =>
    simp only [square, ih, List.sum_cons, Nat.add_mul, Nat.mul_add, Nat.two_mul]
    rw [Nat.mul_comm rest.sum a]
    ac_rfl

-- Given cancellation by nonzero Z², compare the two canonical affine candidates.
theorem signature_x {x r p n radix : Nat} (hx : x < p) (hr : r < n)
    (hp : p < 2 * n) (hb : p < radix) (matchX : Nat → Prop)
    (cancel : ∀ y, y < p → (matchX y ↔ x = y)) (hn : n ≤ p) :
    (matchX r ∨ (r + n < radix ∧ r + n < p ∧ matchX (r+n))) ↔ x % n = r := by
  rw [cancel r (by omega), ← once x n (by omega)]
  by_cases h : r + n < p
  · rw [cancel _ h]
    split <;> omega
  · split <;> omega

-- A terminating prefix of the caller's random stream. Exhaustion models
-- no observed return, not an extra error exposed by the infallible RNG.
def sample (n bits : Nat) (draws : List Nat) : Option Nat :=
  (draws.map (· % 2^bits)).find? (fun d => d != 0 && decide (d < n))

theorem key_valid {n bits d : Nat} {draws : List Nat} (h : sample n bits draws = some d) :
    valid n d ∧ ∃ x ∈ draws, x % 2^bits = d := by
  unfold sample at h
  have v := List.find?_some h
  simp only [Bool.and_eq_true, bne_iff_ne, decide_eq_true_eq] at v
  exact ⟨v, List.mem_map.mp (List.mem_of_find?_eq_some h)⟩

inductive Outcome where
  | waiting
  | error
  | signed (r s : Nat)

-- Each nonce produces either a failed affine conversion or a candidate pair.
def attempts : List (Option (Nat × Nat)) → Outcome
  | [] => .waiting
  | none :: _ => .error
  | some (r,s) :: rest => if r ≠ 0 ∧ s ≠ 0 then .signed r s else attempts rest

def sign (digestBytes : Nat) (entropy : Bool) (stream : List (Option (Nat × Nat))) :
    Nat × Outcome :=
  if digestBytes = 0 then (0, .error)
  else (1, if entropy then attempts stream else .error)

theorem sign_errors (w : Nat) (hw : w ≠ 0) (xs : List (Option (Nat × Nat))) :
    sign 0 true xs = (0, .error) ∧ sign w false xs = (1, .error) ∧
    sign w true (none :: xs) = (1, .error) := by simp [sign, hw, attempts]

theorem retry (r s : Nat) (bad : r = 0 ∨ s = 0) (xs : List (Option (Nat × Nat))) :
    attempts (some (r,s) :: xs) = attempts xs := by
  simp only [attempts]
  split <;> grind

theorem accept (r s : Nat) (hr : r ≠ 0) (hs : s ≠ 0) (xs : List (Option (Nat × Nat))) :
    attempts (some (r,s) :: xs) = .signed r s := by simp [attempts, hr, hs]

-- With Q = dG, the public operation gives the generator multiple u + v*d.
-- State its affine x as a function of the scalar reduced modulo n.
def verdict (n e r d sinv : Nat) (x : Nat → Option Nat) : Prop :=
  let u := e * sinv % n
  let v := r * sinv % n
  ∃ a, x ((u + v*d) % n) = some a ∧ a % n = r

theorem roundtrip {n d e k kinv s sinv a r : Nat} (x : Nat → Option Nat)
    (kValid : k < n) (nonceX : x k = some a) (hr : a % n = r)
    (hs : s = kinv * (e + r*d) % n)
    (ik : k * kinv % n = 1) (is : s * sinv % n = 1) :
    verdict n e r d sinv x := by
  have eq : (e * sinv % n + r * sinv % n * d) % n = k := by
    rw [Nat.mod_add_mod, ← Nat.add_mod_mod (e * sinv) (r * sinv % n * d),
      Nat.mod_mul_mod, Nat.add_mod_mod, Nat.mul_right_comm r sinv d, ← Nat.add_mul]
    calc
      _ = ((k * kinv % n) * (e + r*d) * sinv) % n := by rw [ik, Nat.one_mul]
      _ = (k * ((kinv * (e + r*d) % n * sinv) % n)) % n := by
        rw [Nat.mul_assoc (k * kinv % n), Nat.mod_mul_mod, Nat.mod_mul_mod, Nat.mul_mod_mod]
        simp only [Nat.mul_assoc]
      _ = k := by rw [← hs, is, Nat.mul_one, Nat.mod_eq_of_lt kValid]
  exact ⟨a, by rw [eq, nonceX], hr⟩

-- The first three entries cover outer and delegated signing calls, the
-- next four cover verification. Both signing paths use the final call.
def hashCounts : List Nat → Bool → Nat × Nat × Nat × Nat
  | [signOuter, signMessage, signPre, verifyOuter, verifyMessage, verifyPre, finishV, finishS], ok =>
    (signOuter + signMessage + finishS, signPre + finishS,
     if ok then verifyOuter + verifyMessage + finishV else 0,
     if ok then verifyPre + finishV else 0)
  | _, _ => (0, 0, 0, 0)

def verify (parsed : Bool) (n e r d sinv : Nat) (x : Nat → Option Nat) : Prop :=
  parsed = true ∧ verdict n e r d sinv x

theorem invalid (n e r d sinv : Nat) (x : Nat → Option Nat) :
    ¬ verify false n e r d sinv x ∧ ¬ verify true n e r d sinv (fun _ => none) := by
  simp [verify, verdict]

theorem generated {n d e k kinv s sinv a r : Nat} (x : Nat → Option Nat)
    (kValid : k < n) (nonceX : x k = some a) (hr : a % n = r)
    (hs : s = kinv * (e + r*d) % n)
    (ik : k * kinv % n = 1) (is : s * sinv % n = 1)
    (rv : valid n r) (sv : valid n s) (w : Nat) (rest : List (Option (Nat × Nat))) :
    attempts (some (r,s) :: rest) = .signed r s ∧ raw w n (2*w) r s ∧ verify true n e r d sinv x :=
  ⟨accept r s rv.1 sv.1 rest, ⟨rfl,rv,sv⟩, rfl, roundtrip x kValid nonceX hr hs ik is⟩

theorem mont_finish (m inv limbs t : Nat) (hm : 0 < m) (hr : m < (2^64)^limbs)
    (hinv : (inv * m + 1) % 2^64 = 0) (ht : t < (2^64)^limbs * m) :
    let u := montAcc m inv limbs t
    let r := (2^64)^limbs
    finish r m (u % r) (u / r) = u % m := by
  obtain ⟨q,hq,h⟩ := mont_invariant m inv limbs t hinv
  have hu := (redc hm ht hq h).1
  let u := montAcc m inv limbs t
  let r := (2^64)^limbs
  have split : u / r * r + u % r = u := by
    rw [Nat.mul_comm, Nat.add_comm, Nat.mod_add_div]
  exact (finish_correct (low := u % r) (high := u / r) hr (by rw [split]; exact hu)).trans
    (congrArg (· % m) split)

end Ecdsa

import Ecdsa.Reduction
import Ecdsa.Point

namespace Ecdsa
namespace Indexed

/-- Primality stated without any exponentiation assumption. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ x, 0 < x → x < p → Nat.Coprime p x

private theorem cancel {p a x y : Nat} (ha : Nat.Coprime p a) (hx : x < p) (hy : y < p)
    (eq : a*x % p = a*y % p) : x = y := by
  have le (x y : Nat) (h : x < p) (he : a*x % p = a*y % p) : x ≤ y := by
    have div := Nat.dvd_of_mod_eq_zero (Nat.sub_mod_eq_zero_of_mod_eq he)
    rw [← Nat.mul_sub] at div
    apply Nat.le_of_not_gt
    intro hgt
    have := Nat.le_of_dvd (show 0 < x-y by omega) (ha.dvd_of_dvd_mul_left div)
    omega
  exact Nat.le_antisymm (le _ _ hx eq) (le _ _ hy eq.symm)

/-- Multiply the nonzero residues by a. The product of this permutation
    can be cancelled since every factor is coprime to the modulus. -/
theorem fermat {p a : Nat} (prime : Prime p) (ha : valid p a) : a^(p-1) % p = 1 := by
  let xs := List.range' 1 (p-1)
  let f := fun x => a*x % p
  have hp := prime.1
  have unit := prime.2 a (by exact Nat.pos_of_ne_zero ha.1) ha.2
  have mem (x : Nat) : x ∈ xs ↔ 0 < x ∧ x < p := by simp [xs]; omega
  have nd : xs.Nodup := List.nodup_range' _
  have inj : (xs.map f).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem ?_ nd
    intro x y hx hy ne eq
    exact ne (cancel unit ((mem x).mp hx).2 ((mem y).mp hy).2 eq)
  have sub : xs.map f ⊆ xs := by
    intro y hy
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hy
    obtain ⟨pos,lt⟩ := (mem x).mp hx
    refine (mem _).mpr ⟨Nat.pos_of_ne_zero ?_, Nat.mod_lt _ (by omega)⟩
    intro zero
    have := cancel unit lt (by omega : 0 < p) (by rw [Nat.mul_zero, Nat.zero_mod]; exact zero)
    omega
  have perm : List.Perm (xs.map f) xs := by
    apply (List.perm_ext_iff_of_nodup inj nd).mpr
    intro x
    refine ⟨fun h => sub h, fun hx => ?_⟩
    apply Classical.byContradiction
    intro h
    have extra : (x :: xs.map f).Nodup := List.nodup_cons.mpr ⟨h,inj⟩
    have := extra.length_le_of_subset (l₂ := xs) (by
      intro z hz
      rcases List.mem_cons.mp hz with rfl|hz
      · exact hx
      · exact sub hz)
    simp at this
    omega
  have prod (ys : List Nat) (h : ys ⊆ xs) : Nat.Coprime p ys.prod ∧
      (ys.map f).prod % p = ys.prod * a^ys.length % p := by
    induction ys with
    | nil => simp
    | cons y ys ih =>
      have hy := (mem y).mp (h (List.mem_cons_self ..))
      obtain ⟨hc,eq⟩ := ih (fun _ hz => h (List.mem_cons_of_mem _ hz))
      rw [List.prod_cons]
      refine ⟨(prime.2 y hy.1 hy.2).mul_right hc, ?_⟩
      rw [List.map_cons, List.prod_cons, ← Nat.mul_mod_mod, eq, Nat.mul_mod_mod,
        List.length_cons, Nat.pow_succ]
      unfold f
      rw [Nat.mod_mul_mod]
      congr 1
      ac_rfl
  obtain ⟨hc,eq⟩ := prod xs (fun _ h => h)
  have len : xs.length = p-1 := by simp [xs]
  rw [perm.prod_nat, len] at eq
  exact cancel hc (Nat.mod_lt _ (by omega)) hp (by rw [Nat.mul_mod_mod, Nat.mul_one, eq])

/-- A word shifted into the high part is truncated after OR. Masking
    to at most eight bits discards precisely the same overflow. -/
def window (n a start width : Nat) :=
  let i := start / 64
  let s := start % 64
  let lo := limb a i / 2^s
  let v := if s+width > 64 ∧ i+1 < n then
    (lo ||| (2^(64-s) * limb a (i+1))) % B else lo
  v % 2^width

theorem window_eq (n a start w : Nat) (small : w ≤ 8) (fit : start+w ≤ 64*n) :
    window n a start w = slice a start w := by
  let i := start / 64
  let s := start % 64
  have pos : start = 64*i + s := (Nat.div_add_mod start 64).symm
  have s64 : s < 64 := Nat.mod_lt _ (by decide)
  have p : B = 2^s * 2^(64-s) := by rw [← Nat.pow_add, Nat.add_sub_of_le (by omega)]
  have low : limb a i / 2^s < 2^(64-s) := by
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), Nat.mul_comm, ← p]
    exact limb_lt _ _
  have decomp : a / 2^start = limb a i / 2^s + 2^(64-s)*(a/B^(i+1)) := by
    rw [pos, Nat.pow_add, Nat.pow_mul, ← Nat.div_div_eq_div_mul, split a i]
    rw [show B*(a/B^(i+1)) = 2^s*(2^(64-s)*(a/B^(i+1))) by rw [← Nat.mul_assoc, ← p],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _)]
  have drop (x y z : Nat) (hd : 2^w ∣ z) : (x + z*y) % 2^w = x % 2^w := by
    obtain ⟨j,rfl⟩ := hd
    rw [Nat.mul_assoc, Nat.add_mul_mod_self_left]
  rw [slice, decomp]
  unfold window
  dsimp only
  split
  · have dvd := Nat.pow_dvd_pow 2 (show w ≤ 64 by omega)
    rw [Nat.mod_mod_of_dvd _ dvd, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt low, Nat.add_comm]
    rw [split a (i+1), Nat.mul_add, ← Nat.add_assoc, ← Nat.mul_assoc, Nat.mul_comm _ B,
      Nat.mul_assoc, drop _ _ _ dvd]
  · have short : w ≤ 64-s := by unfold i s at *; omega
    rw [drop _ _ _ (Nat.pow_dvd_pow _ short)]

def digits (n a count : Nat) :=
  ((List.range count).reverse.map fun i => window n a (i*4) 4)

theorem digits_eq (n a count high : Nat) (fit : count*4 ≤ 64*n) :
    (digits n a count).foldl (fun z d => z*16+d) high =
      high*16^count + a % 16^count := by
  induction count generalizing high with
  | zero => simp [digits, Nat.mod_one]
  | succ k ih =>
    have eq : digits n a (k+1) = window n a (k*4) 4 :: digits n a k := by
      simp [digits, List.range_succ]
    rw [eq, List.foldl_cons, ih _ (by omega), window_eq _ _ _ _ (by decide) (by omega),
      slice, Nat.mul_comm k 4, Nat.pow_mul, Nat.pow_succ 16 k, Nat.mod_mul,
      Nat.add_mul, Nat.mul_assoc high, Nat.mul_comm 16, Nat.add_assoc, Nat.add_comm _ (a % _)]
    rw [Nat.mul_comm _ (16^k)]

theorem schedule (n a k : Nat) (fit : (k+1)*4 ≤ 64*n) (top : a < 16^(k+1)) :
    (digits n a k).foldl (fun z d => z*16+d) (window n a (k*4) 4) = a := by
  rw [digits_eq _ _ _ _ (by omega), window_eq _ _ _ _ (by decide) (by omega), slice,
    Nat.mul_comm k 4, Nat.pow_mul, Nat.mod_eq_of_lt (show a / 16^k < 16 by
      rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide : 0 < 16)), ← Nat.pow_succ']
      exact top), Nat.mul_comm, Nat.add_comm]
  exact Nat.mod_add_div a (16^k)

/-- The nonzero, non-single-bit branch of pow_public. The top window
    initializes the accumulator before the remaining windows descend. -/
def powPublic (n m a e k : Nat) :=
  (digits n e k).foldl (montWindow m (montInverse m) n a)
    (montTable m (montInverse m) n a (window n e (k*4) 4))

theorem pow_eq {n m : Nat} (h : Modulus n m) (a e k : Nat)
    (fit : (k+1)*4 ≤ 64*n) (top : e < 16^(k+1)) :
    powPublic n m a e k = montEncode m n (a^e) := by
  rw [powPublic, mont_table _ _ _ _ _ h.large h.inverse,
      mont_power _ _ _ _ _ _ h.large h.inverse, schedule _ _ _ fit top]

end Indexed

open Indexed

theorem mont_inverse {n m : Nat} (h : Modulus n m) (prime : Prime m)
    (a k : Nat) (ha : valid m a) (fit : (k+1)*4 ≤ 64*n) (top : m-2 < 16^(k+1)) :
    mul n m (montEncode m n a) (powPublic n m a (m-2) k) = montEncode m n 1 := by
  have small (x : Nat) : montEncode m n x < m := Nat.mod_lt _ (Nat.lt_trans (by decide) h.large)
  rw [pow_eq h _ _ _ fit top, mul_eq h (Nat.lt_trans (small a) h.fits) (small _),
    mont_product _ _ _ _ _ h.large h.inverse, Nat.mul_comm a, ← Nat.pow_succ,
    show (m-2).succ = m-1 by have := h.large; omega, montEncode, ← Nat.mod_mul_mod, fermat prime ha]
  rfl

end Ecdsa

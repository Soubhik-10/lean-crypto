module

public import Dsa.Native.MlEmbedded
public import Dsa.MlWrapper

@[expose] public section
namespace Dsa.Native.MlTransform
open LeanCrypto Dsa.Ml.Wrapper
open Dsa.Ml.Arithmetic (q)

abbrev R := Fin q
abbrev Index := Fin 256
abbrev Poly := Index → R

def wide (x y : R) :=
  (RustMl.mulMod64 (BitVec.ofNat 32 x.val) (BitVec.ofNat 32 y.val)).toNat

private theorem narrow (x : R) : (BitVec.ofNat 32 x.val).toNat = x.val :=
  Nat.mod_eq_of_lt (by have : x.val < 8380417 := x.isLt; omega)

theorem wide_eq (x y : R) : wide x y = (x*y).val := by
  unfold wide
  rw [MlLink.mul_correct _ _ (by rw [narrow]; exact x.isLt) (by rw [narrow]; exact y.isLt),
    narrow, narrow]
  rfl

def folded (soft : Bool) (x y : R) :=
  (MlEmbedded.mulMod soft (BitVec.ofNat 32 x.val) (BitVec.ofNat 32 y.val)).toNat

theorem folded_eq (soft : Bool) (x y : R) : folded soft x y = (x*y).val := by
  unfold folded
  rw [MlEmbedded.polynomial_product _ _ _ (by rw [narrow]; exact x.isLt)
    (by rw [narrow]; exact y.isLt)]
  exact wide_eq x y

def reciprocal (z : R) := z.val * 2^32 / q
def quotient (z x : R) := x.val * reciprocal z / 2^32

theorem estimate (z x : R) :
    reciprocal z < 2^32 ∧ x.val * reciprocal z < 2^64 ∧ quotient z x < 2^32 ∧
    quotient z x * q ≤ x.val * z.val ∧ x.val * z.val - quotient z x * q < 2*q := by
  have hx := x.isLt
  have hz := z.isLt
  have hr : reciprocal z < 2^32 := by unfold reciprocal; unfold q at *; omega
  have fit : x.val * reciprocal z < 2^64 := by
    have h := Nat.mul_lt_mul_of_lt_of_lt (show x.val < 2^32 by unfold q at hx; omega) hr
    exact h
  refine ⟨hr, fit, by unfold quotient; omega, ?_⟩
  have lo : reciprocal z * q ≤ z.val * 2^32 := Nat.div_mul_le_self _ _
  have hi : z.val * 2^32 < reciprocal z * q + q := by
    unfold reciprocal q; omega
  have a := Nat.mul_le_mul_left x.val lo
  have b := Nat.mul_le_mul_left x.val (Nat.le_of_lt hi)
  simp only [Nat.mul_add, ← Nat.mul_assoc] at a b
  unfold quotient
  unfold q at hx a b ⊢
  omega

def twiddle64 (z x : R) :=
  let k := quotient z x
  let r := BitVec.ofNat 32 x.val * BitVec.ofNat 32 z.val -
    BitVec.ofNat 32 k * BitVec.ofNat 32 q
  (RustMl.canonical (r - BitVec.ofNat 32 q)).toNat

theorem twiddle_eq (z x : R) : twiddle64 z x = (x*z).val := by
  obtain ⟨_, _, _, lo, hi⟩ := estimate z x
  let r := x.val * z.val - quotient z x * q
  have reconstruct := Nat.sub_add_cancel lo
  change r + quotient z x * q = _ at reconstruct
  unfold twiddle64
  dsimp only
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_mul, ← reconstruct, BitVec.ofNat_add,
    BitVec.add_sub_cancel, MlLink.canonical_reduces _ hi]
  change r % q = (x.val * z.val) % q
  rw [← reconstruct, Nat.add_mul_mod_self_right]

local instance : NeZero q := ⟨by decide⟩

inductive Target | narrow32 (soft : Bool) | wide64

def times (t : Target) (x y : R) : R :=
  Fin.ofNat q (match t with | .narrow32 soft => folded soft x y | .wide64 => wide x y)

def scale (t : Target) (z x : R) : R :=
  Fin.ofNat q (match t with | .narrow32 soft => folded soft z x | .wide64 => twiddle64 z x)

private theorem of_val (x : R) : Fin.ofNat q x.val = x := by
  apply Fin.ext
  exact Nat.mod_eq_of_lt x.isLt

theorem times_eq (t : Target) (x y : R) : times t x y = x*y := by
  cases t <;> simp [times, folded_eq, wide_eq]

theorem scale_eq (t : Target) (z x : R) : scale t z x = z*x := by
  cases t
  · simp [scale, folded_eq]
  · simp [scale, twiddle_eq, Fin.mul_comm x z]

theorem signed_bounds (x y : R) :
    x.val + y.val < 2^31 ∧ -8380417 < (x.val : Int) - y.val ∧
    (x.val : Int) - y.val < 8380417 ∧ x.val * 2^32 < 2^64 := by
  have : x.val < 8380417 := x.isLt
  have : y.val < 8380417 := y.isLt
  omega

def add (x y : R) := Fin.ofNat q (RustMl.addMod (BitVec.ofNat 32 x.val) (BitVec.ofNat 32 y.val)).toNat
def diff (x y : R) := Fin.ofNat q (RustMl.canonical (BitVec.ofNat 32 x.val - BitVec.ofNat 32 y.val)).toNat

theorem add_eq (x y : R) : add x y = x+y := by
  unfold add
  rw [MlLink.add_correct _ _ (by rw [narrow]; exact x.isLt) (by rw [narrow]; exact y.isLt),
    narrow, narrow]
  exact of_val (x+y)

theorem diff_eq (x y : R) : diff x y = x-y := by
  have hx := x.isLt
  have hy := y.isLt
  let r := q - y.val + x.val
  have eq : r + y.val = x.val + q := by unfold r; omega
  have hword := congrArg (BitVec.ofNat 32) eq
  rw [BitVec.ofNat_add, BitVec.ofNat_add x.val q] at hword
  have same : BitVec.ofNat 32 x.val - BitVec.ofNat 32 y.val =
      BitVec.ofNat 32 r - BitVec.ofNat 32 q := by
    rw [show BitVec.ofNat 32 x.val = BitVec.ofNat 32 r + BitVec.ofNat 32 y.val -
      BitVec.ofNat 32 q by rw [hword, BitVec.add_sub_cancel],
      BitVec.sub_sub, BitVec.add_comm (BitVec.ofNat 32 q), ← BitVec.sub_sub, BitVec.add_sub_cancel]
  unfold diff
  rw [same, MlLink.canonical_reduces _ (by omega)]
  exact of_val (x-y)

def reverse8 (i : Nat) := (BitVec.ofNat 8 i).reverse.toNat

theorem reversal (i : Nat) (hi : i < 256) : reverse8 (reverse8 i) = i := by
  simp [reverse8, BitVec.reverse_reverse_eq, Nat.mod_eq_of_lt hi]

def powers : Nat → R
  | 0 => 1
  | k+1 => Fin.ofNat q ((powers k).val * 1753)

theorem powers_eq (k : Nat) : (powers k).val = 1753^k % q ∧ (powers k).val * 1753 < 2^63 := by
  constructor
  · induction k with
    | zero => rfl
    | succ k ih => rw [powers, Fin.val_ofNat, ih, Nat.mod_mul_mod, Nat.pow_succ]
  · have : (powers k).val < 8380417 := (powers k).isLt
    omega

def table : Nat → Nat → R
  | 0, _ => 0
  | k+1, i => if reverse8 k = i then powers k else table k i

def zeta (i : Nat) : R := Fin.ofNat q (1753 ^ reverse8 i)

theorem table_eq (i : Nat) (hi : i < 256) : table 256 i = zeta i := by
  have lookup (n : Nat) (hn : n ≤ 256) (lt : reverse8 i < n) :
      table n i = powers (reverse8 i) := by
    induction n with
    | zero => omega
    | succ n ih =>
      rw [table]
      split
      next h => rw [← h, reversal n (by omega)]
      next h =>
        apply ih (by omega)
        have ne : reverse8 i ≠ n := fun eq => h (eq ▸ reversal i hi)
        omega
  rw [lookup _ (by decide) (show reverse8 i < 256 from (BitVec.ofNat 8 i).reverse.isLt)]
  exact Fin.ext (powers_eq _).1

/-- At every scheduled half-width, the chunks are complete. Each offset
    selects the lower or upper member of one disjoint pair. -/
def widths := [128,64,32,16,8,4,2,1]

theorem indices (h : Nat) (hh : h ∈ widths) (i : Index) :
    let b := i.val / (2*h)
    let lo := b * (2*h) + i.val % h
    lo < lo + h ∧ lo + h < 256 ∧ (i.val = lo ∨ i.val = lo + h) ∧
    256/(2*h) + b < 256 ∧ b ≤ 256/h - 1 ∧ 256/h - 1 - b < 256 := by
  simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at hh
  dsimp only
  rcases hh with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

def layer (h : Nat) (op : Nat → R → R → R × R) (x : Poly) : Poly := fun i =>
  let b := i.val / (2*h)
  let lo := b * (2*h) + i.val % h
  let pair := op b (x (Fin.ofNat 256 lo)) (x (Fin.ofNat 256 (lo+h)))
  if i.val = lo then pair.1 else pair.2

/-- FIPS 204 Algorithms 41 and 42. Each pair gives (half-width, first
    exponent index). In the inverse we subtract in reverse order instead
    of negating the twiddle. -/
def forward (x : Poly) (s : Nat × Nat) := layer s.1 (fun b u v =>
  let t := zeta (s.2 + b) * v
  (u + t, u - t)) x

def backward (x : Poly) (s : Nat × Nat) := layer s.1 (fun b u v =>
  (u + v, zeta (s.2 - b) * (v - u))) x

def fipsNTT (x : Poly) :=
  [(128,1),(64,2),(32,4),(16,8),(8,16),(4,32),(2,64),(1,128)].foldl forward x

def invN : R := 8347681

theorem inverse_length : (256 : R) * invN = 1 ∧ ∀ z : R, invN.val * z.val < 2^63 := by
  refine ⟨by decide, ?_⟩
  intro z
  have : z.val < 8380417 := z.isLt
  change 8347681 * z.val < _
  omega

def fipsINTT (x : Poly) : Poly :=
  let y := [(1,255),(2,127),(4,63),(8,31),(16,15),(32,7),(64,3),(128,1)].foldl backward x
  fun i => invN * y i

def nttLayer (t : Target) (x : Poly) (h : Nat) := layer h (fun b u v =>
  let y := scale t (table 256 (256/(2*h)+b)) v
  (add u y, diff u y)) x

def inttLayer (t : Target) (x : Poly) (h : Nat) := layer h (fun b u v =>
  (add u v, scale t (table 256 (256/h-1-b)) (diff v u))) x

theorem ntt_layer (t : Target) (x : Poly) (h : Nat) (hh : h ∈ widths) :
    nttLayer t x h = forward x (h, 256/(2*h)) := by
  funext i
  have bound := (indices h hh i).2.2.2.1
  simp only [nttLayer, forward, layer, table_eq _ bound, add_eq, diff_eq, scale_eq]

theorem intt_layer (t : Target) (x : Poly) (h : Nat) (hh : h ∈ widths) :
    inttLayer t x h = backward x (h, 256/h-1) := by
  funext i
  have bound := (indices h hh i).2.2.2.2.2
  simp only [inttLayer, backward, layer, table_eq _ bound, add_eq, diff_eq, scale_eq]

def lastLayer (t : Target) (x : Poly) :=
  let fused := Fin.ofNat q (invN.val * (table 256 1).val)
  layer 128 (fun _ u v => (scale t invN (add u v), scale t fused (diff v u))) x

theorem final_scale (t : Target) (x : Poly) :
    lastLayer t x = fun i => invN * backward x (128,1) i := by
  funext i
  have one : i.val / (2*128) = 0 := by omega
  have eq : Fin.ofNat q (invN.val * (table 256 1).val) = invN * zeta 1 := by
    rw [table_eq 1 (by decide)]
    rfl
  simp only [lastLayer, layer, eq, one, backward, Nat.sub_zero, add_eq, scale_eq, diff_eq]
  split <;> simp only [Fin.mul_assoc]

def ntt (t : Target) (x : Poly) := rustForward.foldl (nttLayer t) x
def intt (t : Target) (x : Poly) := lastLayer t (rustInverse.foldl (inttLayer t) x)

private theorem schedule (step : Poly → Nat → Poly) (spec : Poly → Nat × Nat → Poly)
    (start : Nat → Nat) (layer_eq : ∀ x h, h ∈ widths → step x h = spec x (h, start h))
    (hs : List Nat) (valid : ∀ h ∈ hs, h ∈ widths) (x : Poly) :
    hs.foldl step x = (hs.map (fun h => (h, start h))).foldl spec x := by
  induction hs generalizing x with
  | nil => rfl
  | cons h hs ih =>
    rw [List.map_cons, List.foldl_cons, List.foldl_cons, layer_eq _ _ (valid h (by simp))]
    exact ih (fun z hz => valid z (by simp [hz])) _

theorem ntt_eq (t : Target) (x : Poly) : ntt t x = fipsNTT x := by
  unfold ntt
  rw [schedule _ _ (fun h => 256/(2*h)) (ntt_layer t) _ (by decide)]
  rfl

theorem intt_eq (t : Target) (x : Poly) : intt t x = fipsINTT x := by
  unfold intt
  rw [final_scale, schedule _ _ (fun h => 256/h-1) (intt_layer t) _ (by decide)]
  rfl

def pointwise (t : Target) (x y : Poly) : Poly := fun i => times t (x i) (y i)

def accumulate (t : Target) (acc x y : Poly) : Poly := fun i =>
  add (acc i) (times t (x i) (y i))

theorem add_pointwise (t : Target) (acc x y : Poly) (i : Index) :
    accumulate t acc x y i = acc i + pointwise t x y i ∧
    pointwise t x y i = x i * y i := ⟨add_eq _ _, times_eq _ _ _⟩

def rowProduct {l : Nat} (t : Target) (a b : Fin l → Poly) :=
  (List.finRange l).foldl (fun acc j => accumulate t acc (a j) (b j)) (fun _ => 0)

def dot {l : Nat} (a b : Fin l → Poly) : Poly := fun i =>
  (List.finRange l).foldl (fun acc j => acc + a j i * b j i) 0

theorem row_product {l : Nat} (t : Target) (a b : Fin l → Poly) :
    rowProduct t a b = dot a b := by
  funext i
  unfold rowProduct dot
  have eval (u : Poly) (j : Fin l) :
      u i + a j i * b j i = accumulate t u (a j) (b j) i := by
    simp only [accumulate, add_eq, times_eq]
  exact (List.foldl_hom (fun u : Poly => u i)
    (g₁ := fun u j => accumulate t u (a j) (b j))
    (g₂ := fun s j => s + a j i * b j i) (init := fun _ => 0)
    (l := List.finRange l) eval).symm

/-- Deterministic SHAKE and samplers. Matrix outputs are canonical NTT
    coefficients, eta outputs canonical coefficient-domain residues. -/
structure Samplers (p : MlParams) where
  expand : Bytes → Field 128
  matrix : List Nat → Fin p.k → Fin p.ell → Poly
  eta : Bytes → Nat → Nat → Poly
  digest : List Nat → Field 64

variable {p : MlParams}

/-- Algorithm 6 before Power2Round. Model the u16 nonce casts and the
    in-place row accumulation, inverse transform and addition separately. -/
def generated (t : Target) (s : Samplers p) (seed : Field 32) (i : Fin p.k) : Poly :=
  let fields := splitSeed (s.expand (seedInput p seed))
  let a := s.matrix (fields.1.map UInt8.toNat)
  let x := fun j : Fin p.ell => ntt t (s.eta fields.2.1 j.val.toUInt16.toNat p.eta)
  let y := s.eta fields.2.1 (p.ell+i.val).toUInt16.toNat p.eta
  let z := intt t (rowProduct t (a i) x)
  fun j => add (z j) (y j)

def fipsRow (s : Samplers p) (seed : Field 32) (i : Fin p.k) : Poly :=
  let (rho, rhoPrime, _) := splitSeed (s.expand (seedInput p seed))
  let a := s.matrix (rho.map UInt8.toNat)
  let x := fun j : Fin p.ell => fipsNTT (s.eta rhoPrime j.val p.eta)
  let z := fipsINTT (dot (a i) x)
  fun j => z j + s.eta rhoPrime (p.ell+i.val) p.eta j

theorem from_seed {pk sig tries : Nat} (layout : Layout p pk sig tries)
    (t : Target) (s : Samplers p) (seed : Field 32) (i : Fin p.k) :
    generated t s seed i = fipsRow s seed i := by
  have hl := layout.2.2.2.2.1
  have hk := layout.2.2.2.2.2.1
  have x : ∀ j : Fin p.ell, j.val.toUInt16.toNat = j.val := fun j =>
    Nat.mod_eq_of_lt (by omega : j.val < 2^16)
  have y : (p.ell+i.val).toUInt16.toNat = p.ell+i.val :=
    Nat.mod_eq_of_lt (by omega : p.ell+i.val < 2^16)
  simp only [generated, fipsRow, x, y, ntt_eq, intt_eq, row_product, add_eq]

def coefficients (x : Poly) := List.ofFn fun i => (x i).val

def rows (t : Target) (s : Samplers p) (seed : Field 32) :=
  List.ofFn fun i => coefficients (generated t s seed i)

theorem generated_rows (t : Target) (s : Samplers p) (seed : Field 32) :
    (rows t s seed).length = p.k ∧ CanonicalRows (rows t s seed) := by
  refine ⟨List.length_ofFn, ?_⟩
  intro xs hx
  obtain ⟨i, rfl⟩ := List.mem_ofFn.mp hx
  refine ⟨List.length_ofFn, ?_⟩
  intro x h
  obtain ⟨j, rfl⟩ := List.mem_ofFn.mp h
  exact (generated t s seed i j).isLt

def transformRow (t : Target) (xs : List Nat) :=
  coefficients (ntt t fun i => Fin.ofNat q (xs[i.val]?.getD 0))

def publicRow (x : Poly) : Poly := fun i => Fin.ofNat q (((x i).val + 4095) / 8192 * 8192)

theorem scaled_range (x : R) : scaled (high x.val) < q := by
  obtain ⟨hi, shift⟩ := rounding_words x.val x.isLt
  have : x.val < 8380417 := x.isLt
  unfold q
  omega

theorem scaled_row (t : Target) (x : Poly) :
    transformRow t ((coefficients x).map fun a => scaled (high a)) =
      coefficients (fipsNTT (publicRow x)) := by
  unfold transformRow
  rw [ntt_eq]
  apply congrArg coefficients
  apply congrArg fipsNTT
  funext i
  obtain ⟨hi, shift⟩ := rounding_words (x i).val (x i).isLt
  rw [coefficients, List.map_ofFn, List.getElem?_ofFn, dite_eq_left i.isLt]
  change Fin.ofNat q (scaled (high (x i).val)) = publicRow x i
  rw [shift, hi]
  rfl

/-- The generated key has the specified t1 transform and is reproduced
    exactly by reimport, including the matrix and public-key digest. -/
def Prepared (pk : Nat) (t : Target) (s : Samplers p) (seed : Field 32) : Prop :=
  let rho := (splitSeed (s.expand (seedInput p seed))).1
  let output := encodePublic s.matrix s.digest (transformRow t) (rho.map UInt8.toNat) (rows t s seed)
  output.1.length = pk ∧ (∀ b ∈ output.1, b < 256) ∧
    decodePublic s.matrix s.digest (transformRow t) p.k output.1 = output.2 ∧
    output.2.2.1 = List.ofFn fun i => coefficients (fipsNTT (publicRow (fipsRow s seed i)))

theorem prepared {pk sig tries : Nat} (layout : Layout p pk sig tries)
    (t : Target) (s : Samplers p) (seed : Field 32) : Prepared pk t s seed := by
  obtain ⟨count, valid⟩ := generated_rows t s seed
  obtain ⟨size, bytes, same⟩ := prepared_public s.matrix s.digest (transformRow t) p pk sig tries
    layout seed s.expand (rows t s seed) count valid
  refine ⟨size, bytes, same, ?_⟩
  simp only [encodePublic, scaledRows, rows, List.map_ofFn, Function.comp_def, scaled_row, from_seed layout]


end Dsa.Native.MlTransform

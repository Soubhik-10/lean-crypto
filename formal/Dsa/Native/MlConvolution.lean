module

public import Dsa.Native.MlComposition

@[expose] public section
namespace Dsa.Native.MlComposition
open MlVerdict
open MlTransform (Index widths)

/-- Multiplication by X within each remaining block, reduced by its
    current root. The initial block wraps with a minus sign. -/
def shift (h : Nat) (x : Poly) : Poly := fun i =>
  if i.val % h = 0 then root h (i.val/h) * get x (i.val+h-1)
  else get x (i.val-1)

def unitAt (h : Nat) : Poly := fun i => if i.val % h = 0 then 1 else 0

private theorem coords (h : Nat) (valid : h ∈ widths) (b : Fin (128/h)) (r : Nat) (lt : r < h) :
    let lo := b.val*(2*h)+r
    lo%256 = lo ∧ (lo+h)%256 = lo+h ∧ lo/(2*h) = b.val ∧
    lo%(2*h) = r ∧ (lo+h)%(2*h) = r+h ∧
    lo/h = 2*b.val ∧ (lo+h)/h = 2*b.val+1 ∧ lo%h = r ∧ (lo+h)%h = r ∧ h < 256 := by
  have hb := b.isLt
  simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at valid
  dsimp only
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega

theorem fwd_unit (h : Nat) (valid : h ∈ widths) :
    fwd h (unitAt (2*h)) = unitAt h := by
  apply by_pairs h valid
  intro b r lt
  obtain ⟨a,c,_,d,e,_,_,f,g,_⟩ := coords h valid b r lt
  dsimp only [fwd]
  rw [pair h valid b r lt]
  simp [get, unitAt, plusPair, a, c, d, e, f, g, show h ≠ 0 by omega]
  constructor <;> grind

private theorem step (t u v : Coeff) :
    (t*t*v+t*u,t*t*v-t*u) = (t*(u+t*v),-t*(u-t*v)) := by
  apply Prod.ext <;> dsimp only <;> grind

theorem fwd_shift (h : Nat) (valid : h ∈ widths) (x : Poly) :
    fwd h (shift (2*h) x) = shift h (fwd h x) := by
  apply by_pairs h valid
  intro b r lt
  obtain ⟨a,c,d,e,f,g,k,l,m,small⟩ := coords h valid b r lt
  dsimp only [fwd]
  rw [pair h valid b r lt]
  have read (n i : Nat) (y : Poly) : get (shift n y) i =
      if i%256%n = 0 then root n (i%256/n) * get y (i%256+n-1)
      else get y (i%256-1) := rfl
  simp only [read, a, c, d, e, f, g, k, l, m, ite_eq_right (show r+h ≠ 0 by omega)]
  cases r with
  | zero =>
    have last := pair h valid b (h-1) (by omega) (plusPair h) x
    have pos : root h (2*b.val) = tw h b := by
      simp [root, Nat.ne_of_lt small]
    have neg : root h (2*b.val+1) = -tw h b := by
      simp [root, Nat.ne_of_lt small, show (2*b.val+1)/2 = b.val by omega]
    simp only [ite_true, pos, neg, ← (roots h valid b).2, Nat.add_zero,
      show b.val*(2*h)+h-1 = b.val*(2*h)+(h-1) by omega,
      show b.val*(2*h)+(2*h)-1 = b.val*(2*h)+(h-1)+h by omega,
      show b.val*(2*h)+h+h-1 = b.val*(2*h)+(h-1)+h by omega,
      (Prod.mk.inj last).1, (Prod.mk.inj last).2, plusPair]
    exact step _ _ _
  | succ r =>
    simp only [Nat.succ_ne_zero, ite_false, Nat.add_succ, Nat.succ_sub_one,
      Nat.succ_add]
    exact (pair h valid b r (by omega) (plusPair h) x).symm

theorem transformed_shift (x : Poly) :
    run widths (shift 256 x) = shift 1 (run widths x) := by
  have h128 := fwd_shift 128 (by decide)
  have h64 := fwd_shift 64 (by decide)
  have h32 := fwd_shift 32 (by decide)
  have h16 := fwd_shift 16 (by decide)
  have h8 := fwd_shift 8 (by decide)
  have h4 := fwd_shift 4 (by decide)
  have h2 := fwd_shift 2 (by decide)
  have h1 := fwd_shift 1 (by decide)
  simp only [Nat.reduceMul] at h128 h64 h32 h16 h8 h4 h2 h1
  simp only [run, widths, List.foldl_cons, List.foldl_nil, h128, h64, h32, h16, h8, h4, h2, h1]

theorem transformed_unit : run widths (unitAt 256) = unitAt 1 := by
  unfold run widths
  simp only [List.foldl_cons, List.foldl_nil]
  rw [fwd_unit 128 (by decide), fwd_unit 64 (by decide), fwd_unit 32 (by decide),
    fwd_unit 16 (by decide), fwd_unit 8 (by decide), fwd_unit 4 (by decide),
    fwd_unit 2 (by decide), fwd_unit 1 (by decide)]

def turn (j : Nat) (x : Poly) : Poly := fun i =>
  let a := get x (i.val+256-j)
  if j ≤ i.val then a else -a

theorem turn_zero (x : Poly) : turn 0 x = x := by
  funext i
  have eq : Fin.ofNat 256 (i.val+256) = i := by
    apply Fin.ext
    simp [Fin.val_ofNat, Nat.mod_eq_of_lt i.isLt]
  simp [turn,get,eq]

theorem turn_succ (x : Poly) (j : Nat) (lt : j+1 < 256) :
    turn (j+1) x = shift 256 (turn j x) := by
  funext i
  by_cases h : i.val = 0
  · simp only [turn,shift, h, Nat.zero_mod, Nat.zero_div, ite_true, root, get,
      Fin.val_ofNat, show ¬j+1 ≤ 0 by omega, ite_false, show (0+256-1)%256 = 255 by decide,
      show j ≤ 255 by omega, show 255+256-j = 0+256-(j+1)+256 by omega]
    have eq (k) : Fin.ofNat 256 (k+256) = Fin.ofNat 256 k := by
      apply Fin.ext; simp [Fin.val_ofNat]
    rw [eq]
    grind
  · simp only [shift, Nat.mod_eq_of_lt i.isLt, ite_eq_right h, get, turn, Fin.val_ofNat,
      Nat.mod_eq_of_lt (show i.val-1 < 256 by omega),
      show i.val-1+256-j = i.val+256-(j+1) by omega, show j ≤ i.val-1 ↔ j+1 ≤ i.val by omega]

def zero : Poly := fun _ => 0

theorem zero_eq : run widths zero = zero := by
  have h := linear zero zero 1
  have z : add zero (smul 1 zero) = zero := rfl
  rw [z] at h
  funext i
  have e := congrFun h i
  change run widths zero i = run widths zero i + 1 * run widths zero i at e
  change run widths zero i = 0
  grind

def terms (a b : Poly) (js : List Index) : Poly :=
  js.foldr (fun j acc => add acc (smul (a j) (turn j.val b))) zero

def residue (z : Int) : Coeff := ⟨(z % 8380417).toNat, by omega⟩

private theorem res_add (a b : Int) : residue (a+b) = residue a + residue b := by
  apply Fin.ext
  simp only [Fin.val_add, residue]
  omega

private theorem res_times (x y : Coeff) :
    residue ((x.val*y.val : Nat) : Int) = x*y ∧
    residue (-((x.val*y.val : Nat) : Int)) = x*(-y) := by
  have eq : x*(-y) = -(x*y) := by grind
  rw [eq]
  constructor <;> apply Fin.ext <;> simp only [residue, Fin.val_mul, Fin.neg_def] <;> omega

theorem product_terms (a b : Poly) : mul a b = terms a b (List.finRange 256) := by
  funext i
  let contribution (j : Index) :=
    let t := (a j).val * (get b (i.val+256-j.val)).val
    if j ≤ i then (t : Int) else -(t : Int)
  change residue ((List.finRange 256).map contribution).sum = terms a b _ i
  generalize List.finRange 256 = js
  induction js with
  | nil => rfl
  | cons j rest ih =>
    rw [List.map_cons, List.sum_cons, res_add,Lean.Grind.Fin.add_comm,ih]
    change terms a b rest i + residue (contribution j) = terms a b rest i + a j * turn j.val b i
    apply congrArg (terms a b rest i + ·)
    simp only [contribution, turn, Fin.le_def]
    split
    · exact (res_times (a j) _).1
    · exact (res_times (a j) _).2

private theorem delta (j i : Index) :
    turn j.val (unitAt 256) i = if i = j then 1 else 0 := by
  simp only [turn,get,unitAt,Fin.val_ofNat]
  by_cases h : i = j
  · subst j
    simp [show i.val+256-i.val = 256 by omega]
  · have neq : i.val ≠ j.val := fun he => h (Fin.ext he)
    have lo : 0 < i.val+256-j.val := by omega
    have hi : i.val+256-j.val < 512 := by omega
    have ne : (i.val+256-j.val)%256%256 ≠ 0 := by omega
    rw [ite_eq_right h, ite_eq_right ne]
    split <;> rfl

private theorem identity (a : Poly) : terms a (unitAt 256) (List.finRange 256) = a := by
  funext i
  have atIndex (js : List Index) (nd : js.Nodup) :
      terms a (unitAt 256) js i = if i ∈ js then a i else 0 := by
    induction js with
    | nil => rfl
    | cons j js ih =>
      obtain ⟨fresh,tail⟩ := List.nodup_cons.mp nd
      change terms a (unitAt 256) js i + a j * turn j.val (unitAt 256) i = _
      rw [delta, ih tail]
      by_cases h : i = j
      · subst j; simp [fresh]; grind
      · simp [h]; grind
  have nd : (List.finRange 256).Nodup := (List.pairwise_lt_finRange 256).imp Fin.ne_of_lt
  rw [atIndex _ nd, ite_eq_left (List.mem_finRange i)]

private theorem turns (b : Poly) (j : Nat) (lt : j < 256) :
    run widths (turn j b) = pointwise (run widths (turn j (unitAt 256))) (run widths b) := by
  induction j with
  | zero =>
    rw [turn_zero, turn_zero, transformed_unit]
    funext i
    simp [pointwise, unitAt, Nat.mod_one, Fin.one_mul]
  | succ j ih =>
    rw [turn_succ _ _ lt, turn_succ _ _ lt, transformed_shift, transformed_shift, ih (by omega)]
    funext i
    simp [shift, get, pointwise, Nat.mod_one, Fin.mul_assoc]

theorem convolution (a b : Poly) :
    run widths (mul a b) = pointwise (run widths a) (run widths b) := by
  have distribute (js : List Index) : run widths (terms a b js) =
      pointwise (run widths (terms a (unitAt 256) js)) (run widths b) := by
    induction js with
    | nil =>
      change run widths zero = pointwise (run widths zero) _
      rw [zero_eq]
      funext i
      exact (Fin.zero_mul _).symm
    | cons j js ih =>
      change run widths (add (terms a b js) (smul (a j) (turn j.val b))) =
        pointwise (run widths (add (terms a (unitAt 256) js)
          (smul (a j) (turn j.val (unitAt 256))))) _
      rw [linear, linear, ih, turns b j.val j.isLt]
      funext i
      simp only [add,smul,pointwise]
      grind
  rw [product_terms,distribute,identity]

end Dsa.Native.MlComposition

module

public import Dsa.Native.MlTransform
public import Dsa.Native.MlVerdict

@[expose] public section
namespace Dsa.Native.MlComposition
open MlTransform (Index widths zeta forward backward fipsNTT fipsINTT invN)

open MlVerdict

def tw (h b : Nat) : Coeff := zeta (128/h+b)
def revTw (h b : Nat) : Coeff := zeta (256/h-1-b)

def root (h b : Nat) : Coeff :=
  if h = 256 then -1 else if b%2 = 0 then tw h (b/2) else -tw h (b/2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
/-- The forward and reverse butterflies pair complementary powers of the
    checked table. The two children of a block use opposite square roots. -/
theorem roots (h : Nat) (valid : h ∈ widths) (b : Fin (128/h)) :
    tw h b * revTw h b = -1 ∧
    tw h b * tw h b = root (2*h) b := by
  simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at valid
  rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> revert b <;> decide +kernel

def get (x : Poly) (i : Nat) := x (Fin.ofNat 256 i)

/- The same layer expressed with the verifier's coefficient type.
   The schedule equalities below check both expressions by reduction. -/
def layer (h : Nat) (op : Nat → Coeff → Coeff → Coeff × Coeff) (x : Poly) : Poly := fun i =>
  let b := i.val / (2*h)
  let lo := b * (2*h) + i.val % h
  let out := op b (x (Fin.ofNat 256 lo)) (x (Fin.ofNat 256 (lo+h)))
  if i.val = lo then out.1 else out.2

theorem pair (h : Nat) (valid : h ∈ widths) (b : Fin (128/h)) (r : Nat) (lt : r < h)
    (op : Nat → Coeff → Coeff → Coeff × Coeff) (x : Poly) :
    let lo := b.val * (2*h) + r
    let y := layer h op x
    (get y lo, get y (lo+h)) = op b.val (get x lo) (get x (lo+h)) := by
  let lo := b.val * (2*h) + r
  have idx : lo % 256 = lo ∧ (lo+h)%256 = lo+h ∧ lo/(2*h) = b.val ∧
      (lo+h)/(2*h) = b.val ∧ lo%h = r ∧ (lo+h)%h = r := by
    have hb := b.isLt
    simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at valid
    unfold lo
    rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  obtain ⟨a,c,d,e,f,g⟩ := idx
  have diff : lo + h ≠ lo := by omega
  unfold lo at a c d e f g diff
  simp only [get, layer, Fin.val_ofNat, a, c, d, e, f, g,
    ite_true, ite_eq_right diff]

private theorem undo (z w u v c : Coeff) (hw : z*w = -1) :
    (c*(u + z*v) + c*(u - z*v), w * (c*(u - z*v) - c*(u + z*v))) =
      (2*c*u,2*c*v) := by
  apply Prod.ext <;> dsimp only <;> grind

theorem by_pairs (h : Nat) (valid : h ∈ widths) (x y : Poly)
    (same : ∀ (b : Fin (128/h)) r, r < h →
      let lo := b.val*(2*h)+r
      (get x lo, get x (lo+h)) = (get y lo, get y (lo+h))) : x = y := by
  funext i
  obtain ⟨_,_,atIndex,_,_,_⟩ := MlTransform.indices h valid i
  have bounds : i.val / (2*h) < 128/h ∧ i.val%h < h := by
    simp only [widths, List.mem_cons, List.not_mem_nil, or_false] at valid
    rcases valid with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  have eq := same ⟨_,bounds.1⟩ _ bounds.2
  dsimp only at eq
  suffices get x i.val = get y i.val by simpa [get] using this
  rcases atIndex with a|a
  · rw [a]; exact (Prod.mk.inj eq).1
  · rw [a]; exact (Prod.mk.inj eq).2

def plusPair (h b : Nat) (u v : Coeff) := (u + tw h b * v,u - tw h b * v)
def minusPair (h b : Nat) (u v : Coeff) := (u + v,revTw h b * (v-u))

def fwd (h : Nat) (x : Poly) : Poly := layer h (plusPair h) x
def rev (h : Nat) (x : Poly) : Poly := layer h (minusPair h) x

def smul (c : Coeff) (x : Poly) : Poly := fun i => c*x i

theorem undo_layer (h : Nat) (valid : h ∈ widths) (x : Poly) (c : Coeff) :
    rev h (smul c (fwd h x)) = smul (2*c) x := by
  apply by_pairs h valid
  intro b r lt
  have step := pair h valid b r lt (plusPair h) x
  unfold rev fwd
  dsimp only
  rw [pair h valid b r lt]
  have get_smul (a : Coeff) (v : Poly) (i : Nat) : get (smul a v) i = a*get v i := rfl
  rw [get_smul, get_smul, get_smul, get_smul, (Prod.mk.inj step).1, (Prod.mk.inj step).2]
  exact undo _ _ _ _ _ (roots h valid b).1

def run (hs : List Nat) (x : Poly) := hs.foldl (fun y h => fwd h y) x
def factor : Nat → Coeff
  | 0 => 1
  | n+1 => 2 * factor n

private theorem unroll (hs : List Nat) (valid : ∀ h ∈ hs, h ∈ widths) (x : Poly) :
    hs.foldr rev (run hs x) = smul (factor hs.length) x := by
  induction hs generalizing x with
  | nil => funext i; exact (Fin.one_mul (x i)).symm
  | cons h hs ih =>
    change rev h (hs.foldr rev (run hs (fwd h x))) = _
    rw [ih (fun k hk => valid k (by simp [hk])), undo_layer h (valid h (by simp))]
    rfl

theorem forward_eq (x : Poly) : fipsNTT x = run widths x := by
  let stage : Poly → Nat × Nat → Poly := forward
  have steps (hs : List Nat) :
      (hs.map (fun h => (h,128/h))).foldl stage x = run hs x := by
    rw [List.foldl_map, run]
    rfl
  have same : widths.map (fun h => (h,128/h)) =
      [(128,1),(64,2),(32,4),(16,8),(8,16),(4,32),(2,64),(1,128)] := by decide
  have eq := steps widths
  rw [same] at eq
  exact eq

def norm : Coeff := invN
theorem reverse_eq (x : Poly) :
    fipsINTT x = smul norm (widths.foldr rev x) := by
  let stage : Poly → Nat × Nat → Poly := backward
  have steps (hs : List Nat) :
      (hs.reverse.map (fun h => (h,256/h-1))).foldl stage x = hs.foldr rev x := by
    rw [List.foldl_map, List.foldl_reverse]
    rfl
  have same : widths.reverse.map (fun h => (h,256/h-1)) =
      [(1,255),(2,127),(4,63),(8,31),(16,15),(32,7),(64,3),(128,1)] := by decide
  have eq := steps widths
  rw [same] at eq
  exact congrArg (smul norm) eq

theorem inverse (x : Poly) : fipsINTT (fipsNTT x) = x := by
  rw [forward_eq, reverse_eq, unroll widths (fun _ h => h)]
  funext i
  change norm * (factor widths.length * x i) = x i
  rw [← Fin.mul_assoc, show norm * factor widths.length = 1 by decide, Fin.one_mul]

private theorem fwd_linear (h : Nat) (x y : Poly) (c : Coeff) :
    fwd h (add x (smul c y)) = add (fwd h x) (smul c (fwd h y)) := by
  funext i
  simp only [fwd, layer, plusPair, add, smul]
  split <;> grind

theorem linear (x y : Poly) (c : Coeff) :
    run widths (add x (smul c y)) = add (run widths x) (smul c (run widths y)) := by
  generalize widths = hs
  induction hs generalizing x y with
  | nil => rfl
  | cons h hs ih =>
    change run hs (fwd h (add x (smul c y))) = _
    rw [fwd_linear, ih]
    rfl

end Dsa.Native.MlComposition

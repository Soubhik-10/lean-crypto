module
public import Dsa.Native.MlConvolution

@[expose] public section
namespace Dsa.Native.MlComposition
open MlVerdict LeanCrypto
open MlTransform (Target widths)

variable {p : MlParams}

theorem plus (a b : Poly) : run widths (add a b) = add (run widths a) (run widths b) := by
  have one (x : Poly) : smul 1 x = x := by funext i; exact Fin.one_mul _
  simpa only [one] using linear a b 1

theorem minus (a b : Poly) : run widths (sub a b) = sub (run widths a) (run widths b) := by
  have neg (x y : Poly) : add x (smul (-1) y) = sub x y := by
    funext i
    simp only [sub, add, smul]
    grind
  simpa only [neg] using linear a b (-1)

def checked (t : Target) (op : Ops p) : Ops p :=
  { op with ntt := MlTransform.ntt t, inv := MlTransform.intt t }

theorem transform (t : Target) (op : Ops p) : Transform (checked t op) := by
  have forward : (checked t op).ntt = run widths := by
    funext x
    exact (MlTransform.ntt_eq t x).trans (forward_eq x)
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro a
    exact (MlTransform.intt_eq t (MlTransform.ntt t a)).trans
      ((congrArg MlTransform.fipsINTT (MlTransform.ntt_eq t a)).trans (inverse a))
  · rw [forward]; exact zero_eq
  · intro a b; rw [forward]; exact (plus a b).symm
  · intro a b; rw [forward]; exact (minus a b).symm
  · intro a b; rw [forward]; exact (convolution a b).symm

private theorem injective {x y : Poly} (h : run widths x = run widths y) : x = y := by
  rw [← forward_eq, ← forward_eq] at h
  exact (inverse x).symm.trans ((congrArg MlTransform.fipsINTT h).trans (inverse y))

/-- Transfer the pointwise ring laws through the checked, injective transform. -/
theorem linearity : Linear := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro a b c
    apply injective
    simp only [convolution, plus]
    funext i
    simp only [pointwise, add]
    grind
  · intro a b c
    apply injective
    simp only [convolution, minus]
    funext i
    simp only [pointwise, sub]
    grind
  · intro a b c
    apply injective
    simp only [convolution]
    funext i
    simp only [pointwise]
    grind
  · intro a
    apply injective
    change run widths (mul a zero) = run widths zero
    rw [convolution,zero_eq]
    funext i
    simp only [pointwise,zero]
    grind

def Verdict (p : MlParams) : Prop :=
  ∀ (t : Target) (op : Ops p) (gen : Generate p) (sign : Sign p)
    (vk : Key p) (msg ctx raw : Bytes),
    let native := checked t op
    Dsa.Ml.Wrapper.verify (params native gen sign) p (tail native) (vk,vk) msg ctx raw = true ↔
      fips native vk msg ctx raw

theorem verdict (profile : Profile p) : Verdict p := fun t op =>
  MlVerdict.verdict profile (checked t op) (transform t op)

private theorem redo (z w u v c : Coeff) (hw : z*w = -1) :
    (c*(u+v)+z*(c*(w*(v-u))),c*(u+v)-z*(c*(w*(v-u)))) =
      (2*c*u,2*c*v) := by
  apply Prod.ext <;> dsimp only <;> grind

theorem redo_layer (h : Nat) (valid : h ∈ widths) (x : Poly) (c : Coeff) :
    fwd h (smul c (rev h x)) = smul (2*c) x := by
  apply by_pairs h valid
  intro b r lt
  have step := pair h valid b r lt (minusPair h) x
  unfold rev fwd
  dsimp only
  rw [pair h valid b r lt]
  have get_smul (a : Coeff) (v : Poly) (i : Nat) : get (smul a v) i = a*get v i := rfl
  rw [get_smul, get_smul, get_smul, get_smul, (Prod.mk.inj step).1, (Prod.mk.inj step).2]
  exact redo _ _ _ _ _ (roots h valid b).1

theorem right_inverse (x : Poly) : run widths (MlTransform.fipsINTT x) = x := by
  have steps (hs : List Nat) (valid : ∀ h ∈ hs, h ∈ widths) (c : Coeff) :
      run hs (smul c (hs.foldr rev x)) = smul (factor hs.length * c) x := by
    induction hs generalizing c with
    | nil => change smul c x = smul (1*c) x; rw [Fin.one_mul]
    | cons h hs ih =>
      change run hs (fwd h (smul c (rev h (hs.foldr rev x)))) = _
      rw [redo_layer h (valid h (by simp)), ih (fun k hk => valid k (by simp [hk]))]
      rw [List.length_cons, factor, Fin.mul_comm 2 (factor hs.length), Fin.mul_assoc]
  rw [reverse_eq, steps widths (fun _ h => h), show factor widths.length * norm = 1 by decide]
  funext i
  exact Fin.one_mul _

end Dsa.Native.MlComposition

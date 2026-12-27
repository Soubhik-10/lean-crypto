module
public import Dsa.Native.MlNative

@[expose] public section
namespace Dsa.Native.MlComposition
open MlVerdict LeanCrypto Dsa.Ml.Wrapper
open MlTransform (Target widths Index)

variable {p : MlParams}

/-- The only primitive inputs to expansion and verification. -/
structure Source (p : MlParams) where
  shake : Bytes → (n : Nat) → Field n
  matrix : List Nat → Fin p.k → Fin p.ell → Poly
  eta : Bytes → Nat → Nat → Poly
  challenge : Bytes → Nat → Poly

def samplers (s : Source p) : MlTransform.Samplers p where
  expand bs := s.shake bs 128
  matrix := s.matrix
  eta := s.eta
  digest xs := s.shake (xs.map Nat.toUInt8) 64

def fields (s : Source p) (seed : Field 32) :=
  splitSeed (s.shake (seedInput p seed) 128)

def encoded (t : Target) (s : Source p) (seed : Field 32) :=
  let inputs := samplers s
  encodePublic s.matrix inputs.digest (MlTransform.transformRow t)
    ((fields s seed).1.map UInt8.toNat) (MlTransform.rows t inputs seed)

def key (profile : Profile p) (t : Target) (s : Source p) (seed : Field 32) : Key p :=
  ⟨((encoded t s seed).1.map Nat.toUInt8).toArray, by
    have size := (MlTransform.prepared (layout profile) t (samplers s) seed).1
    rw [List.size_toArray, List.length_map]
    exact size⟩

def reimport (t : Target) (s : Source p) (vk : Key p) :=
  decodePublic s.matrix (samplers s).digest (MlTransform.transformRow t) p.k
    (vk.toList.map UInt8.toNat)

theorem same_key (profile : Profile p) (t : Target) (s : Source p) (seed : Field 32) :
    reimport t s (key profile t s seed) = (encoded t s seed).2 ∧
    (encoded t s seed).2.2.2 = s.shake (key profile t s seed).toList 64 := by
  obtain ⟨_,bounded,eq,_⟩ := MlTransform.prepared (layout profile) t (samplers s) seed
  have bytes : (key profile t s seed).toList = (encoded t s seed).1.map Nat.toUInt8 := by
    simp only [key, Vector.toList_mk]
  rw [bytes]
  refine ⟨?_,rfl⟩
  have decoded : (key profile t s seed).toList.map UInt8.toNat = (encoded t s seed).1 := by
    rw [bytes, List.map_map]
    apply List.map_congr_left (g := id) (fun i hi => ?_) |>.trans (List.map_id _)
    exact Nat.mod_eq_of_lt (bounded i hi)
  rw [reimport,decoded]
  exact eq

def fetch (xs : List (List Nat)) (i : Nat) : Poly := fun j =>
  Fin.ofNat 8380417 (((xs[i]?).getD [])[j.val]?.getD 0)

private theorem fetched (rows : Fin p.k → Poly) (i : Fin p.k) :
    fetch (List.ofFn fun j => MlTransform.coefficients (rows j)) i.val = rows i := by
  funext j
  simp only [fetch, MlTransform.coefficients, List.getElem?_ofFn, dite_eq_left i.isLt,
    dite_eq_left j.isLt, Option.getD_some]
  exact Fin.ext (Nat.mod_eq_of_lt (rows i j).isLt)

def backward (x : Poly) : Poly := MlTransform.fipsINTT x

/-- Read the coefficient-domain views of the cached matrix and scaled
    rows. The multiplier undoes the public 13-bit shift modulo q. -/
def ops (t : Target) (s : Source p) : Ops p where
  shake := s.shake
  challenge := s.challenge
  ntt := MlTransform.ntt t
  inv := MlTransform.intt t
  matrix vk i j := if hi : i < p.k then if hj : j < p.ell then
      backward ((reimport t s vk).1 ⟨i,hi⟩ ⟨j,hj⟩)
    else zero else zero
  t1 vk i := smul (-1023) (backward (fetch (reimport t s vk).2.1 i))

theorem rescale (x : Poly) : scale (smul (-1023) x) = x := by
  funext j
  change -1023 * x j * 8192 = x j
  rw [Fin.mul_comm _ (x j), Fin.mul_assoc, show (-1023 : Coeff) * 8192 = 1 by decide, Fin.mul_one]

theorem prepared_row_eq (profile : Profile p) (t : Target) (s : Source p)
    (seed : Field 32) (i : Fin p.k) :
    scale ((ops t s).t1 (key profile t s seed) i.val) =
      MlTransform.publicRow (MlTransform.fipsRow (samplers s) seed i) := by
  have rows : (encoded t s seed).2.2.1 = List.ofFn fun j =>
      MlTransform.coefficients (MlTransform.fipsNTT (MlTransform.publicRow
        (MlTransform.fipsRow (samplers s) seed j))) :=
    (MlTransform.prepared (layout profile) t (samplers s) seed).2.2.2
  change scale (smul (-1023) _) = _
  rw [rescale, (same_key profile t s seed).1, rows]
  have hit := fetched (p := p) (fun j =>
    MlTransform.fipsNTT (MlTransform.publicRow (MlTransform.fipsRow (samplers s) seed j))) i
  rw [hit]
  exact inverse _

theorem range_eq (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem
  · simp
  · intro i hi hj
    simp

theorem row_dot {n : Nat} (a : Fin n → Poly) (b : Nat → Poly)
    (rows : Nat → Poly) (matchRow : ∀ j : Fin n, rows j.val = MlTransform.fipsINTT (a j)) :
    dot rows b (List.range n) =
      MlTransform.fipsINTT (MlTransform.dot a (fun j => MlTransform.fipsNTT (b j.val))) := by
  have same : run widths (dot rows b (List.range n)) =
      MlTransform.dot a (fun j => MlTransform.fipsNTT (b j.val)) := by
    rw [← range_eq n]
    funext i
    unfold dot MlTransform.dot
    rw [List.foldl_map]
    have step (acc : Poly) (j : Fin n) :
        run widths acc i + a j i * run widths (b j.val) i =
          run widths (add acc (mul (rows j.val) (b j.val))) i := by
      rw [plus, convolution, matchRow j, right_inverse]
      rfl
    have eq := List.foldl_hom (fun acc => run widths acc i)
      (g₁ := fun acc (j : Fin n) => add acc (mul (rows j.val) (b j.val)))
      (g₂ := fun acc j => acc + a j i * run widths (b j.val) i)
      (init := zero) (l := List.finRange n) step
    rw [zero_eq] at eq
    have ff : MlTransform.fipsNTT = run widths := funext forward_eq
    rw [ff]
    exact eq.symm
  rw [← same, ← forward_eq, inverse]

def secret1 (s : Source p) (seed : Field 32) (j : Nat) :=
  s.eta (fields s seed).2.1 j p.eta

def secret2 (s : Source p) (seed : Field 32) (i : Nat) :=
  s.eta (fields s seed).2.1 (p.ell+i) p.eta

def expanded (t : Target) (s : Source p) (seed : Field 32) (i : Fin p.k) : Poly :=
  MlTransform.generated t (samplers s) seed i

def rounded (x : Poly) : Poly := MlTransform.publicRow x

/-- The secret row stores the canonical difference before its NTT. -/
def low (x : Poly) : Poly := fun j => MlTransform.diff (x j) (rounded x j)

theorem low_eq (x : Poly) : sub x (low x) = rounded x := by
  funext j
  have diff : low x j = x j - rounded x j := MlTransform.diff_eq _ _
  rw [sub,diff]
  grind

theorem expansion (profile : Profile p) (t : Target) (s : Source p)
    (seed : Field 32) (i : Fin p.k) :
    add (dot ((ops t s).matrix (key profile t s seed) i.val) (secret1 s seed) (List.range p.ell))
      (secret2 s seed i.val) = expanded t s seed i := by
  let a := s.matrix ((fields s seed).1.map UInt8.toNat) i
  have row (j : Fin p.ell) : (ops t s).matrix (key profile t s seed) i.val j.val =
      MlTransform.fipsINTT (a j) := by
    simp only [ops, dite_eq_left i.isLt, dite_eq_left j.isLt, (same_key profile t s seed).1]
    rfl
  rw [row_dot a _ _ row]
  exact (MlTransform.from_seed (layout profile) t (samplers s) seed i).symm

def secret0 (t : Target) (s : Source p) (seed : Field 32) (i : Nat) :=
  if h : i < p.k then low (expanded t s seed ⟨i,h⟩) else zero

theorem public_term (profile : Profile p) (t : Target) (s : Source p)
    (seed : Field 32) (i : Nat) (hi : i < p.k) :
    scale ((ops t s).t1 (key profile t s seed) i) =
      sub (add (dot ((ops t s).matrix (key profile t s seed) i)
        (secret1 s seed) (List.range p.ell)) (secret2 s seed i)) (secret0 t s seed i) := by
  rw [expansion profile t s seed ⟨i,hi⟩,secret0,dite_eq_left hi,low_eq]
  have same : expanded t s seed ⟨i,hi⟩ = MlTransform.fipsRow (samplers s) seed ⟨i,hi⟩ :=
    MlTransform.from_seed (layout profile) t (samplers s) seed _
  rw [same]
  exact prepared_row_eq profile t s seed ⟨i,hi⟩

def generated (profile : Profile p) (t : Target) (s : Source p) (seed : Field 32) :
    Generated (ops t s) (key profile t s seed) :=
  ⟨secret1 s seed, secret2 s seed, secret0 t s seed, public_term profile t s seed⟩

end Dsa.Native.MlComposition

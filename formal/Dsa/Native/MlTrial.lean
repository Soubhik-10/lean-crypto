module
public import Dsa.Native.MlReadback
public import Dsa.Native.MlBound

@[expose] public section
namespace Dsa.Native.MlComposition
open LeanCrypto MlVerdict Dsa.Ml.Wrapper
open MlTransform (Target widths Index)

variable {p : MlParams}

abbrev Mask := Field 64 → UInt16 → Nat → Poly

def lift (x : Poly) : Signing.Poly := fun i => (x i).val
def reduce (x : Signing.Poly) : Poly := fun i => residue (x i)

theorem reduce_lift (x : Poly) : reduce (lift x) = x := by
  funext i
  apply Fin.ext
  simp only [reduce, lift, residue]
  omega

def center (x : Int) : Int := (RustMl.center (BitVec.ofInt 32 x)).toInt

theorem center_eq (x : Coeff) :
    center x.val = if x.val ≤ 4190208 then (x.val : Int) else (x.val : Int) - 8380417 := by
  have exactWord : (BitVec.ofInt 32 x.val).toNat = x.val := by
    rw [BitVec.toNat_ofInt]
    omega
  rw [center, MlLink.center_correct _ (by rw [exactWord]; exact x.isLt), exactWord]
  rfl

theorem center_roundtrip (x : Coeff) : residue (center x.val) = x := by
  rw [center_eq]
  apply Fin.ext
  simp only [residue]
  split <;> omega

theorem center_small (x : Coeff) (n : Nat) (ok : (center x.val).natAbs < n) :
    Small x (n-1) := by
  unfold Small
  rw [center_eq] at ok
  split at ok <;> omega

def parts (profile : Profile p) (x : Int) : Fin (2^Signing.highBits p) × Int :=
  let pair := machine p (residue x)
  (⟨pair.1, by
    rw [show pair = split p (residue x) from decompose profile _]
    exact (fits profile _ false).1⟩,pair.2)

theorem parts_eq (profile : Profile p) (x : Coeff) :
    (parts profile x.val).1.val = (split p x).1 ∧
    (parts profile x.val).2 = (split p x).2 := by
  have r : residue x.val = x := by apply Fin.ext; simp only [residue]; omega
  simp only [parts,r,decompose profile,and_self]

def primitives (profile : Profile p) (t : Target) (s : Source p) (mask : Mask) :
    Signing.Primitives p where
  hash := s.shake
  matrix vk i j := lift (run widths ((ops t s).matrix vk i.val j.val))
  sampleMask seed nonce g := lift (mask seed nonce g)
  challenge field tau := lift (s.challenge field.toList tau)
  ntt x := lift (run widths (reduce x))
  intt x := lift (backward (reduce x))
  pointwise x y := lift (pointwise (reduce x) (reduce y))
  add x y := lift (add (reduce x) (reduce y))
  sub x y := lift (sub (reduce x) (reduce y))
  center := center
  decompose := parts profile

theorem primitive_calls (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (x y : Poly) :
    let prim := primitives profile t s mask
    prim.ntt (lift x) = lift (MlTransform.ntt t x) ∧
    prim.intt (lift x) = lift (MlTransform.intt t x) ∧
    prim.pointwise (lift x) (lift y) = lift (MlTransform.pointwise t x y) ∧
    prim.add (lift x) (lift y) = lift (fun i => MlTransform.add (x i) (y i)) ∧
    prim.sub (lift x) (lift y) = lift (fun i => MlTransform.diff (x i) (y i)) := by
  simp only [primitives,reduce_lift]
  refine ⟨congrArg lift ((MlTransform.ntt_eq t x).trans (forward_eq x)).symm,
    congrArg lift (MlTransform.intt_eq t x).symm, ?_, ?_, ?_⟩
  · exact congrArg lift (funext fun i => (MlTransform.times_eq t (x i) (y i)).symm)
  · exact congrArg lift (funext fun i => (MlTransform.add_eq (x i) (y i)).symm)
  · exact congrArg lift (funext fun i => (MlTransform.diff_eq (x i) (y i)).symm)

def secret (profile : Profile p) (t : Target) (s : Source p) (seed : Field 32) :
    Signing.Secret p where
  publicKey := key profile t s seed
  key := ⟨(fields s seed).2.2.toArray, by
    rw [List.size_toArray]
    exact (seed_split p seed (samplers s).expand).2.2.1⟩
  s1 j := lift (run widths (secret1 s seed j.val))
  s2 j := lift (run widths (secret2 s seed j.val))
  t0 j := lift (run widths (secret0 t s seed j.val))

theorem cached_matrix (t : Target) (s : Source p) (vk : Key p) (i : Fin p.k) (j : Fin p.ell) :
    run widths ((ops t s).matrix vk i.val j.val) = (reimport t s vk).1 i j := by
  simp only [ops, dite_eq_left i.isLt, dite_eq_left j.isLt]
  exact right_inverse _

theorem cached_row (t : Target) (s : Source p) (vk : Key p) (i : Fin p.k) :
    run widths (scale ((ops t s).t1 vk i.val)) = fetch (reimport t s vk).2.1 i.val := by
  simp only [ops,rescale]
  exact right_inverse _

theorem untransform (x : Poly) : backward (run widths x) = x := by
  rw [← forward_eq]
  exact inverse x

theorem product (x y : Poly) :
    backward (pointwise (run widths x) (run widths y)) = mul x y := by
  rw [← convolution,untransform]

theorem commitment (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (vk : Key p) (y : Nat → Poly) (i : Fin p.k) :
    Signing.commitment (primitives profile t s mask) vk (fun j => lift (y j.val)) i =
      lift (w (ops t s) vk y i.val) := by
  let a := (ops t s).matrix vk i.val
  have fold (js : List (Fin p.ell)) (z : Poly) :
      js.foldl (fun acc j => lift (add (reduce acc)
        (pointwise (run widths (a j.val)) (run widths (y j.val))))) (lift (run widths z)) =
        lift (run widths (js.foldl (fun acc j => add acc (mul (a j.val) (y j.val))) z)) := by
    induction js generalizing z with
    | nil => rfl
    | cons j js ih =>
      rw [List.foldl_cons, List.foldl_cons, reduce_lift, ← convolution, ← plus, ih]
  have start : (fun _ : Index => (0 : Int)) = lift (run widths zero) := by rw [zero_eq]; rfl
  simp only [Signing.commitment, primitives, reduce_lift]
  rw [start,fold,reduce_lift,untransform]
  unfold w dot
  rw [← range_eq p.ell,List.foldl_map]
  rfl

theorem high (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (x : Poly) :
    (Signing.packHigh (primitives profile t s mask) (lift x)).map Nat.toUInt8 =
      encode p (List.ofFn fun j => (split p (x j)).1) := by
  rw [Signing.high_encoding profile]
  simp only [primitives,lift, (parts_eq profile _).1]
  rfl

def challengeBytes (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (vk : Key p) (msg : Bytes) (y : Nat → Poly) :=
  let prim := primitives profile t s mask
  let com := Signing.commitment prim vk (fun j => lift (y j.val))
  let packed := (List.finRange p.k).flatMap fun i => Signing.packHigh prim (com i)
  s.shake ((mu (ops t s) vk msg).toList ++ packed.map Nat.toUInt8) p.challengeBytes

theorem challenge_bytes (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (vk : Key p) (msg : Bytes) (y : Nat → Poly) :
    challengeBytes profile t s mask vk msg y =
      digest (ops t s) vk msg (fun i => List.ofFn fun j => (split p (w (ops t s) vk y i j)).1) := by
  simp only [challengeBytes,commitment,List.map_flatMap,high,digest,← range_eq p.k,List.flatMap_map]
  rfl

end Dsa.Native.MlComposition

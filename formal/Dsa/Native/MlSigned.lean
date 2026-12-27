module
public import Dsa.Native.MlTrial

@[expose] public section
namespace Dsa.Native.MlComposition
open LeanCrypto MlVerdict Dsa.Ml.Wrapper
open MlTransform (Target widths Index)

variable {p : MlParams}

/-- The signed coefficients and sparsity required from the FIPS samplers.
    The matrix and masks can be arbitrary for the verification identity. -/
structure SamplerBounds (s : Source p) : Prop where
  eta : ∀ seed nonce j, Small (s.eta seed nonce p.eta j) p.eta
  sparse : ∀ bs, ((List.finRange 256).filter fun j => s.challenge bs p.tau j != 0).length ≤ p.tau
  signs : ∀ bs j, Small (s.challenge bs p.tau j) 1

def masks (p : MlParams) (mask : Mask) (seed : Field 64) (i j : Nat) :=
  mask seed (i*p.ell+j).toUInt16 (2^p.gammaBits)

def candidate (profile : Profile p) (t : Target) (s : Source p) (seed : Field 32)
    (m : Bytes) (y : Nat → Poly) : Signing.Trial p :=
  let vk := key profile t s seed
  let com := w (ops t s) vk y
  let field := digest (ops t s) vk m (fun i => List.ofFn fun j => (split p (com i j)).1)
  let c := s.challenge field.toList p.tau
  let r := fun i => sub (com i) (mul c (secret2 s seed i))
  let d := fun i => mul c (secret0 t s seed i)
  { challenge := field
    z := fun i j => center (add (y i.val) (mul c (secret1 s seed i.val)) j).val
    low := fun i j => (split p (r i.val j)).2
    delta := fun i j => center (d i.val j).val
    bits := fun i j => decide ((split p (r i.val j + d i.val j)).1 ≠ (split p (r i.val j)).1) }

private theorem hint_bit (profile : Profile p) (x d : Coeff) :
    ((parts profile x.val).1 != (parts profile (((x.val : Int)+d.val)%8380417)).1) =
      decide ((split p (x+d)).1 ≠ (split p x).1) := by
  have sum : ((x.val : Int)+d.val)%8380417 = ((x+d).val : Int) := by
    rw [Fin.val_add]
    omega
  rw [sum]
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, decide_eq_true_eq, ne_eq, Fin.ext_iff, (parts_eq profile _).1]
  exact not_congr eq_comm

theorem trial_eq (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (seed : Field 32) (m : Bytes) (nonceSeed : Field 64) (i : Nat) :
    Signing.trial (primitives profile t s mask) (secret profile t s seed)
      (key profile t s seed) (mu (ops t s) (key profile t s seed) m) nonceSeed i =
    candidate profile t s seed m (masks p mask nonceSeed i) := by
  let vk := key profile t s seed
  let prim := primitives profile t s mask
  let y := masks p mask nonceSeed i
  have draws : (fun j : Fin p.ell => prim.sampleMask nonceSeed
      (i*p.ell+j.val).toUInt16 (2^p.gammaBits)) = (fun j => lift (y j.val)) := rfl
  have hash : prim.hash ((mu (ops t s) vk m).toList ++
      ((List.finRange p.k).flatMap fun r => Signing.packHigh prim
        (Signing.commitment prim vk (fun j => lift (y j.val)) r)).map Nat.toUInt8)
        p.challengeBytes =
      digest (ops t s) vk m (fun r => List.ofFn fun j => (split p (w (ops t s) vk y r j)).1) :=
    challenge_bytes profile t s mask vk m y
  unfold Signing.trial
  dsimp only
  rw [draws,hash]
  simp only [commitment]
  simp only [candidate, primitives, secret, reduce_lift, product]
  simp only [lift, hint_bit, (parts_eq profile _).2]
  rfl

theorem signed (profile : Profile p) (t : Target) (s : Source p) (samplers : SamplerBounds s)
    (seed : Field 32) (m : Bytes) (y : Nat → Poly)
    (ok : Signing.valid (candidate profile t s seed m y) = true) :
    Signed (ops t s) (key profile t s seed) (generated profile t s seed) m
      (emitted (candidate profile t s seed m y)) y := by
  let trial := candidate profile t s seed m y
  let c := s.challenge trial.challenge.toList p.tau
  have hash : challenge (ops t s) (emitted trial) = c := by
    rw [challenge,(payload profile trial ok).2.1]
    rfl
  obtain ⟨_,low,delta⟩ := bounds trial ok
  refine ⟨?_, (payload profile trial ok).2.1, ?_, ?_, ?_, ?_⟩
  · intro i hi
    rw [hash]
    funext j
    have read : decodedResponse p (emitted (candidate profile t s seed m y)) i =
        List.ofFn (trial.z ⟨i,hi⟩) := decoded profile trial ok ⟨i,hi⟩
    simp only [zVec, ite_eq_left hi, read, List.getElem?_ofFn, dite_eq_left j.isLt,
      Option.getD_some]
    exact center_roundtrip (add (y i) (mul c (secret1 s seed i)) j)
  · intro i hi j
    have beta : p.beta = p.tau*p.eta := by rcases profile with rfl|rfl <;> decide
    rw [hash,beta]
    exact sparse_product c _ p.tau p.eta (samplers.sparse _) (samplers.signs _)
      (samplers.eta _ _) j
  · intro i hi j
    rw [residual,hash]
    exact low ⟨i,hi⟩ j
  · intro i hi j
    rw [hash]
    exact center_small _ _ (delta ⟨i,hi⟩ j)
  · intro i hi j
    rw [hint_output profile trial ok ⟨i,hi⟩ j, raised, residual, hash]
    exact decide_eq_true_eq.to_iff

theorem successful (profile : Profile p) (t : Target) (s : Source p) (samplers : SamplerBounds s)
    (mask : Mask) (seed random : Field 32) (msg ctx out raw : Bytes)
    (result : Signing.native (primitives profile t s mask) (secret profile t s seed)
      (key profile t s seed) msg ctx random out = (.ok (),raw)) :
    ctx.length < 256 ∧ raw.length = expected p ∧ admissible p raw = true ∧
    ∃ y, Signed (ops t s) (key profile t s seed) (generated profile t s seed)
      (frame ctx msg) raw y := by
  rw [Signing.native] at result
  split at result
  next h =>
    refine ⟨h,?_⟩
    rw [message_frame,Signing.loop_eq] at result
    split at result
    · cases result
    next i selected =>
      have ok := List.find?_some selected
      let sk := secret profile t s seed
      let vk := key profile t s seed
      let rep := mu (ops t s) vk (frame ctx msg)
      let nonceSeed := s.shake (maskInput sk.key random rep) 64
      let trial := Signing.trial (primitives profile t s mask) sk vk rep nonceSeed i
      change Signing.valid trial = true at ok
      have bytes : emitted trial = raw := (Prod.mk.inj result).2
      rw [← bytes]
      refine ⟨(payload profile trial ok).1,admissible_output profile trial ok,?_⟩
      have eq : trial = candidate profile t s seed (frame ctx msg) (masks p mask nonceSeed i) :=
        trial_eq profile t s mask seed (frame ctx msg) nonceSeed i
      rw [eq] at ok ⊢
      exact ⟨_,signed profile t s samplers seed _ _ ok⟩
  · cases result

end Dsa.Native.MlComposition

module
public import Dsa.Native.MlSigned

@[expose] public section
namespace Dsa.Native.MlComposition
open LeanCrypto MlVerdict Dsa.Ml.Wrapper
open MlTransform (Target)

variable {p : MlParams}

/-- Pass the first accepted encoding through the native signature codec.
    The successful-call lemma below proves that decoding cannot fail here. -/
def adapt (p : MlParams) : Except Unit (Field (expected p)) → Except Unit (Signature p)
  | .error e => .error e
  | .ok bytes => if ok : admissible p bytes.toList then .ok ⟨bytes,ok⟩ else .error ()

def signer (profile : Profile p) (t : Target) (s : Source p) (mask : Mask) : Sign p :=
  fun random seed m => adapt p (Signing.specification profile (primitives profile t s mask)
    random (secret profile t s seed) m)

def engine (profile : Profile p) (t : Target) (s : Source p) (mask : Mask) :=
  params (ops t s) (key profile t s) (signer profile t s mask)

def into (profile : Profile p) (t : Target) (s : Source p) (mask : Mask) :
    NativeSign (engine profile t s mask) :=
  fun seed => Signing.native (primitives profile t s mask) (secret profile t s seed)

theorem encoded_success (profile : Profile p) (t : Target) (s : Source p) (mask : Mask)
    (seed random : Field 32) (msg ctx out raw : Bytes) (short : ctx.length < 256)
    (ok : admissible p raw = true)
    (result : Signing.native (primitives profile t s mask) (secret profile t s seed)
      (key profile t s seed) msg ctx random out = (.ok (),raw)) :
    ∃ sig, signer profile t s mask random seed (frame ctx msg) = .ok sig ∧ sig.val.toList = raw := by
  let f := Signing.inputs (primitives profile t s mask) (secret profile t s seed)
    (key profile t s seed) (frame ctx msg) random
  rw [Signing.native,ite_eq_left short,message_frame] at result
  change Signing.loop f out (List.range (attempts p.ell)) = _ at result
  rw [Signing.refinement profile] at result
  change ∃ sig, adapt p (Signing.reference profile f) = .ok sig ∧ sig.val.toList = raw
  cases h : Signing.reference profile f with
  | error e => rw [h] at result; cases result
  | ok bytes =>
    rw [h] at result
    have same : bytes.toList = raw := (Prod.mk.inj result).2
    have valid : admissible p bytes.toList = true := same ▸ ok
    exact ⟨⟨bytes,valid⟩,by rw [adapt,dite_eq_left valid],same⟩

theorem accepted (profile : Profile p) (t : Target) (s : Source p) (samplers : SamplerBounds s)
    (mask : Mask) (seed random : Field 32) (msg ctx out raw : Bytes)
    (result : Signing.native (primitives profile t s mask) (secret profile t s seed)
      (key profile t s seed) msg ctx random out = (.ok (),raw)) :
    let vk := key profile t s seed
    verify (engine profile t s mask) p (tail (ops t s)) (vk,vk) msg ctx raw = true := by
  obtain ⟨valid,_,ok,facts⟩ := successful profile t s samplers mask seed random msg ctx out raw result
  obtain ⟨sig,success,bytes⟩ :=
    encoded_success profile t s mask seed random msg ctx out raw valid ok result
  have law : Transform (ops t s) := transform t (ops t s)
  rw [← bytes]
  apply roundtrip profile (ops t s) law MlComposition.linearity (key profile t s)
    (signer profile t s mask) seed random msg ctx valid (generated profile t s seed) sig success
  intro a h
  rw [success] at h
  cases h
  rw [bytes]
  exact facts

private theorem owned_success {pk sig : Nat} (e : Dsa.Ml.Params pk sig)
    (f : Bytes → Write e) (raw : Bytes) (ok : owned e f = .ok raw) :
    f (List.replicate sig 0) = (.ok (),raw) := by
  unfold owned at ok
  cases h : f (List.replicate sig 0) with
  | mk status bytes =>
    rw [h] at ok
    cases status with
    | error _ => cases ok
    | ok u => cases u; cases ok; rfl

def PublicRoundtrip (p : MlParams) (samples : Source p → Prop := SamplerBounds) : Prop :=
  ∃ profile : Profile p, ∀ (t : Target) (s : Source p), samples s →
    ∀ (mask : Mask) (seed random : Field 32) (msg ctx raw : Bytes),
    let e := engine profile t s mask
    let sign := into profile t s mask
    let sk := cached e seed
    let vk := cloned e sk
    tryFrom e (asRef e vk).toList = .ok vk ∧
    (((∃ out, deterministic e sign sk msg ctx out = (.ok (),raw) ∨
        (randomized e sign sk msg ctx (some random) () out).2 = (.ok (),raw)) ∨
      owned e (deterministic e sign sk msg ctx) = .ok raw ∨
      owned e (fun out => (randomized e sign sk msg ctx (some random) () out).2) = .ok raw) →
      verify e p (tail (ops t s)) vk msg ctx raw = true)

theorem public_roundtrip (profile : Profile p) : PublicRoundtrip p := by
  refine ⟨profile, ?_⟩
  intro t s samplers mask seed random msg ctx raw e sign sk vk
  refine ⟨(exact_import e _ vk).mpr ⟨rfl,rfl⟩, ?_⟩
  intro success
  have writes : ∃ out, deterministic e sign sk msg ctx out = (.ok (),raw) ∨
      (randomized e sign sk msg ctx (some random) () out).2 = (.ok (),raw) := by
    rcases success with buffer|det|rnd
    · exact buffer
    · exact ⟨_,Or.inl (owned_success e _ _ det)⟩
    · exact ⟨_,Or.inr (owned_success e
        (fun out => (randomized e sign sk msg ctx (some random) () out).2) raw rnd)⟩
  obtain ⟨out,done⟩ := writes
  by_cases bad : 255 < ctx.length ∨ out.length ≠ expected p
  · have reject := rejected e sign sk msg ctx out (some random) () bad
    rcases done with h|h
    · rw [reject.1] at h; cases h
    · rw [reject.2] at h; cases h
  have size : out.length = expected p := by omega
  have forward := forwarded e sign sk msg ctx out random () (by omega) size
  rcases done with h|h
  · rw [forward.1] at h
    exact accepted profile t s samplers mask seed (Vector.replicate 32 0) msg ctx out raw h
  · rw [forward.2] at h
    exact accepted profile t s samplers mask seed random msg ctx out raw h

end Dsa.Native.MlComposition

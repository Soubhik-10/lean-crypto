module
public import Dsa.MlDsa44
public import Dsa.MlDsa65
public import Dsa.SlhDsaShake128s
public import Dsa.SlhDsaShake256s
public import Dsa.SlhDsaShake256f
public import Dsa.Native.MlSampling
public import Dsa.Native.SlhDsaShake128s
public import Dsa.Native.SlhDsaShake256s
public import Dsa.Native.SlhDsaShake256f

@[expose] public section
namespace Dsa.Native.Traits
open LeanCrypto

def Accepts {S V : Type} {w : Nat} (api : Methods S V Unit w) (sk : S) : Prop :=
  ∀ (msg : Bytes) (sig : Field w), api.sign sk msg = .ok sig →
    api.verify (api.verifyingKey sk) msg sig.toList = true

theorem digest {S V : Type} {w : Nat} {api : Methods S V Unit w} {sk : S}
    (proved : Accepts api sk) (d : Field 32) (sig : Field w)
    (ok : api.sign sk d.toList = .ok sig) (prehash : Bytes) :
    frame [] d.toList = 0 :: 0 :: d.toList ∧ frame [] d.toList ≠ 1 :: prehash ∧
      api.verify (api.verifyingKey sk) d.toList sig.toList = true :=
  ⟨(digest_input d prehash).1, (digest_input d prehash).2, proved _ _ ok⟩

section ML
open Dsa.Ml.Wrapper MlComposition MlVerdict
variable {p : MlParams} (profile : Profile p) (t : MlTransform.Target) (s : Source p)
  (mask : Mask)

/-- The first accepted trial passes the native codec. Exhaustion propagates
    an error through the owned signature conversion without changing output. -/
theorem store_eq (bounds : SamplerBounds s) :
    SignContract (engine profile t s mask) (into profile t s mask) := by
  have calls (seed : Field 32) (msg ctx : Bytes) (r : Field 32) (out : Bytes)
      (short : ctx.length < 256) :
      Signing.native (primitives profile t s mask) (secret profile t s seed)
          (key profile t s seed) msg ctx r out =
        store (engine profile t s mask) out
          ((signer profile t s mask r seed (frame ctx msg)).map Subtype.val) := by
    let f := Signing.inputs (primitives profile t s mask) (secret profile t s seed)
      (key profile t s seed) (frame ctx msg) r
    have loopEq : Signing.native (primitives profile t s mask) (secret profile t s seed)
        (key profile t s seed) msg ctx r out = Signing.loop f out (List.range (attempts p.ell)) := by
      rw [Signing.native, ite_eq_left short, message_frame]
      rfl
    rw [loopEq, Signing.refinement profile]
    change _ = store (engine profile t s mask) out
      ((adapt p (Signing.reference profile f)).map Subtype.val)
    cases result : Signing.reference profile f with
    | error e => cases e; rfl
    | ok bytes =>
      rw [Signing.refinement profile, result] at loopEq
      have valid := (successful profile t s bounds mask seed r msg ctx out bytes.toList loopEq).2.2.1
      rw [adapt, dite_eq_left valid]
      rfl
  exact ⟨fun sk msg ctx out h _ => calls sk msg ctx (Vector.replicate 32 0) out h,
         fun sk msg ctx r out h _ => calls sk msg ctx r out h⟩

def MlResult (scheme : Scheme)
    (api : Methods (Field 32) (Ml.VerifyingKey (engine profile t s mask)) Unit (expected p)) : Prop :=
  let e := engine profile t s mask
  let sign := into profile t s mask
  api.signerScheme = scheme ∧ api.verifierScheme = scheme ∧
  ∀ seed,
    let vk := api.verifyingKey seed
    let encoded := (Ml.asRef e vk).toList
    encoded = (key profile t s seed).toList ∧
    tryFrom e encoded = .ok (vk.encoded,vk.key) ∧
    reimport t s vk.encoded = (MlComposition.encoded t s seed).2 ∧
    (∀ msg, owned e (deterministic e sign (cached e seed) msg []) =
      (api.sign seed msg).map Vector.toList) ∧
    (∀ msg raw, verify e p (tail (ops t s)) (vk.encoded,vk.key) msg [] raw =
      api.verify vk msg raw) ∧ Accepts api seed

theorem ml (streams : MlSampling.Streams s) {scheme : Scheme}
    (api : Methods (Field 32) (Ml.VerifyingKey (engine profile t s mask)) Unit (expected p))
    (delegates : Delegates api scheme (Ml.verifyingKey (engine profile t s mask))
      (Ml.signWithContext (engine profile t s mask))
      (Ml.verifyWithContext (engine profile t s mask))) :
    MlResult profile t s mask scheme api := by
  let e := engine profile t s mask
  let sign := into profile t s mask
  have bounds := MlSampling.sampler_bounds profile s streams
  have storeOk := store_eq profile t s mask bounds
  have check := MlVerdict.contract profile (ops t s) (transform t (ops t s))
    (key profile t s) (signer profile t s mask)
  have ⟨hs,hv,hk,hsign,hverify⟩ := delegates
  refine ⟨hs,hv,?_⟩
  intro seed
  dsimp only
  rw [hk]
  refine ⟨rfl,(exact_import e _ _).mpr ⟨rfl,rfl⟩,(same_key profile t s seed).1,?_,?_,?_⟩
  · intro msg
    rw [hsign]
    exact (owned_refines e storeOk seed msg [] none ()).1
  · intro msg raw
    rw [hverify]
    exact verify_refines e (MlVerdict.layout profile) check _ _ _ _
  · intro msg raw
    apply trait_roundtrip _ _ _ _ _ delegates
    intro ok
    rw [← verify_refines e (MlVerdict.layout profile) check]
    let out := List.replicate (expected p) (0 : UInt8)
    have len : out.length = expected p := by simp [out]
    have run := deterministic_into e storeOk seed msg [] out len
    rw [ok,(forwarded e sign _ msg [] out (Vector.replicate 32 0) () (by decide) len).1] at run
    exact accepted profile t s bounds mask seed (Vector.replicate 32 0) msg [] out raw.toList run

theorem ml44 (t : MlTransform.Target) (s : Source RustMl.MlDsa44)
    (streams : MlSampling.Streams s) (mask : Mask) :
    MlResult (.inl rfl) t s mask .MlDsa44
      (Dsa.MlDsa44.api (engine (.inl rfl) t s mask)) :=
  ml _ _ _ _ streams _ (Dsa.MlDsa44.traits _)

theorem ml65 (t : MlTransform.Target) (s : Source RustMl.MlDsa65)
    (streams : MlSampling.Streams s) (mask : Mask) :
    MlResult (.inr rfl) t s mask .MlDsa65
      (Dsa.MlDsa65.api (engine (.inr rfl) t s mask)) :=
  ml _ _ _ _ streams _ (Dsa.MlDsa65.traits _)

end ML

section SLH
open Dsa.Slh Dsa.Native.Slh Dsa.Native.Slh.Engine
variable {p : SlhParams} (v : Supported p) (shake : Shake)

def SlhResult (scheme : Scheme)
    (api : Methods (Secret p.n) (Public p.n) Unit (RustSlh.signatureLen p)) : Prop :=
  api.signerScheme = scheme ∧ api.verifierScheme = scheme ∧
  (∀ seed prf pub, Accepts api (new (engine shake v) seed prf pub)) ∧
  ∀ (ops : Construction.Ops p.n), Construction.Ordered ops →
    (∀ seed prf pub, Construction.checked v shake ops (RustSlhApi.newKey (engine shake v) seed prf pub)
      = some (new (engine shake v) seed prf pub)) ∧
    ∀ (h : Verify.Hashes p), Verify.HashContract h shake → ∀ bits, 32 ≤ bits →
    ∀ (bytes : Bytes) sk, Construction.checked v shake ops bytes = some sk →
    let vk := api.verifyingKey sk
    RustSlhApi.importBytes (4*p.n) bytes = .ok sk ∧
    RustSlhApi.publicKey sk = vk.toList ∧
    RustSlhApi.importBytes (2*p.n) (RustSlhApi.exportBytes vk) = .ok vk ∧
    (∀ msg, RustSlhApi.signInto (engine shake v) sk msg [] none (RustSlh.signatureLen p) =
      api.sign sk msg) ∧
    (∀ msg raw, Verify.verify h bits vk.toList msg [] raw = api.verify vk msg raw) ∧
    (∀ msg (dst : Bytes), dst.length = RustSlh.signatureLen p →
      Construction.sign v shake ops bits none h sk msg [] dst none =
        (api.sign sk msg).toOption.map Vector.toList) ∧
    Accepts api sk

theorem slh {scheme : Scheme}
    (api : Methods (Secret p.n) (Public p.n) Unit (RustSlh.signatureLen p))
    (delegates : Delegates api scheme verifyingKey (signWithContext (engine shake v))
      (verifyWithContext (engine shake v))) : SlhResult v shake scheme api := by
  have ⟨hs,hv,hk,hsign,hverify⟩ := delegates
  refine ⟨hs,hv,?_,?_⟩
  · intro seed prf pub msg raw
    apply trait_roundtrip _ _ _ _ _ delegates
    exact fun ok => signed_verifies _ (correct shake v) (generated_valid _ seed prf pub) ok
  intro ops ordered
  refine ⟨Construction.generated v shake ops ordered,?_⟩
  intro h hash bits wide bytes sk checked
  have bytesEq := ((Construction.checked_iff v shake ops ordered bytes sk).mp checked).1
  have signed := fun msg dst len => Construction.signed v shake ops ordered bits wide none h hash
    sk msg [] dst none bytes checked trivial (by decide) len
  dsimp only
  rw [hk,bytesEq]
  refine ⟨(try_from_bytes _ _ _).mpr rfl, (SlhWrapper.raw_keys sk (verifyingKey sk) []).2.2.2.1,
    (try_from_bytes _ _ _).mpr rfl, ?_, ?_, ?_, ?_⟩
  · intro msg
    rw [hsign]
    exact SlhWrapper.deterministic _ _ _ _
  · intro msg raw
    rw [hverify]
    exact Verify.imported v h shake hash bits wide _ _ _ _
  · intro msg dst len
    rw [hsign,(signed msg dst len).1]
    rfl
  · intro msg raw
    apply trait_roundtrip _ _ _ _ _ delegates
    intro result
    change Except.ok (Construction.signature v shake sk msg [] none) = _ at result
    cases result
    rw [← Verify.imported v h shake hash bits wide]
    exact (signed msg (List.replicate (RustSlh.signatureLen p) 0) (by simp)).2

theorem slh128s (shake : Shake) :
    let v : Supported RustSlh.SlhDsaShake128s :=
      ⟨SlhDsaShake128s.core.2.1, by decide, by decide, by decide⟩
    SlhResult v shake .SlhDsaShake128s (Dsa.SlhDsaShake128s.api (engine shake v)) := by
  intro v
  exact slh v shake _ (Dsa.SlhDsaShake128s.traits _)

theorem slh256s (shake : Shake) :
    let v : Supported RustSlh.SlhDsaShake256s :=
      ⟨SlhDsaShake256s.core.2.1, by decide, by decide, by decide⟩
    SlhResult v shake .SlhDsaShake256s (Dsa.SlhDsaShake256s.api (engine shake v)) := by
  intro v
  exact slh v shake _ (Dsa.SlhDsaShake256s.traits _)

theorem slh256f (shake : Shake) :
    let v : Supported RustSlh.SlhDsaShake256f :=
      ⟨SlhDsaShake256f.core.2.1, by decide, by decide, by decide⟩
    SlhResult v shake .SlhDsaShake256f (Dsa.SlhDsaShake256f.api (engine shake v)) := by
  intro v
  exact slh v shake _ (Dsa.SlhDsaShake256f.traits _)

end SLH
end Dsa.Native.Traits

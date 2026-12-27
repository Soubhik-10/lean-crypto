import Ecdsa.Public
import Facade.Contracts

namespace Facade.Signing

open LeanCrypto Adapters.Sha2 Ecdsa.Nonce Ecdsa.Signing

/-- The facade uses an infallible CryptoRng. A finite observation without
a signature is not evidence of a returned Rust error. -/
inductive Failure where
  | borrowed | noSignature

variable {v : Variant} {R : Type}

def backend (o : Ops v) (draw : R → Field (width v) × R) (n : Nat)
    (k : Key v) (msg : Bytes) (rng : R) : Except Failure (Field (2*width v)) × R :=
  let step := draw rng
  match signBytes o k msg (some step.1) n with
  | none => (.error .noSignature, step.2)
  | some bytes => (.ok bytes, step.2)

theorem draws (o : Ops v) (draw : R → Field (width v) × R) (n : Nat)
    (k : Key v) (msg msg' : Bytes) (rng : R) :
    Rust.sign (backend o draw n) .borrowed false k msg rng = (.error .borrowed, rng) ∧
    ∀ out, signBytes o k msg (some (draw rng).1) n = some out →
      Rust.sign (backend o draw n) .borrowed true k msg'
        (Rust.sign (backend o draw n) .borrowed true k msg rng).2 =
        backend o draw n k msg' (draw rng).2 := by
  refine ⟨rfl, ?_⟩
  intro out completed
  apply Facade.successive (backend o draw n) .borrowed k msg msg' rng (.ok out)
  simp [backend, completed]

def Correct (v : Variant) (tag : Nat × Nat × Bool) : Prop :=
  ∀ {R : Type} (o : Ops v) (draw : R → Field (width v) × R) (n : Nat)
    (available : Bool) (k : Key v) (msg : Bytes) (rng next : R) (out : Field (2*width v)),
    Rust.sign (backend o draw n) .borrowed available k msg rng = (.ok out, next) →
    available = true ∧ Rust.verify (checkRaw o) (publicKey o k tag.2.2) msg out.toList = true

private theorem linked (tag : Nat × Nat × Bool) (curve : tag = Rust.p384 ∨ tag = Rust.p521)
    (agreement : Agreement v) : Correct v tag := by
  intro R o draw n available k msg rng next out ok
  refine Facade.roundtrip (backend o draw n) .borrowed (publicKey o) (checkRaw o)
    ?_ tag curve available k msg rng next out ok
  intro key m state raw after h
  dsimp only [backend] at h
  cases signed : signBytes o key m (some (draw state).1) n with
  | none => rw [signed] at h; cases h
  | some bytes =>
    rw [signed] at h
    cases h
    exact agreement o key m _ n raw signed

theorem p384 : Correct .sha384 Rust.p384 :=
  linked _ (Or.inl rfl) Ecdsa.Signing.p384

theorem p521 : Correct .sha512 Rust.p521 :=
  linked _ (Or.inr rfl) Ecdsa.Signing.p521

/-- The facade dispatches raw message verification. The first clause
covers every input, independently of any call to signing. -/
def Encoded (v : Variant) (tag : Nat × Nat × Bool) : Prop :=
  ∀ {G : Type} (c : Ecdsa.Public.Curve v G),
    (∀ key msg sig, Rust.verify c.rawMessage key msg sig ↔ c.accepts .raw key (.message msg) sig) ∧
    ∀ {R : Type} (draw : R → Field (width v) × R) (n : Nat)
      (available : Bool) (k : Key v) (msg : Bytes) (rng next : R) (out : Field (2*width v)),
      Rust.sign (backend c.ops draw n) .borrowed available k msg rng = (.ok out, next) →
      available = true ∧ Rust.verify c.rawMessage (publicKey c.ops k tag.2.2) msg out.toList = true

private theorem encoded {tag : Nat × Nat × Bool} (correct : Correct v tag)
    (verdict : Ecdsa.Public.Verdict v) : Encoded v tag := by
  intro G c
  constructor
  · intro key msg sig
    rw [Facade.verdict]
    exact verdict c .raw key (.message msg) sig
  · intro R draw n available k msg rng next out h
    obtain ⟨available,ok⟩ := correct c.ops draw n available k msg rng next out h
    exact ⟨available,by rw [Facade.verdict, c.checkRaw_eq]; exact ok⟩

theorem p384_encoded : Encoded .sha384 Rust.p384 :=
  encoded p384 Ecdsa.Public.p384_verdict

theorem p521_encoded : Encoded .sha512 Rust.p521 :=
  encoded p521 Ecdsa.Public.p521_verdict

end Facade.Signing

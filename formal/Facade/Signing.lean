import Ecdsa.Signing
import Facade.Contracts

namespace Facade.Signing

open LeanCrypto Adapters.Sha2 Ecdsa.Nonce Ecdsa.Signing

/-- A bounded observation records a failed borrow or draw separately.
A prefix without a signature makes no progress claim. Only successful observations carry bytes. -/
inductive Failure where
  | borrowed | entropy | noSignature

variable {v : Variant} {R : Type}

def backend (o : Ops v) (draw : R → Option (Field (width v)) × R) (n : Nat)
    (k : Key v) (msg : Bytes) (rng : R) : Except Failure (Field (2*width v)) × R :=
  let (entropy,next) := draw rng
  match entropy with
  | none => (.error .entropy, next)
  | some bs =>
    match signBytes o k msg (some bs) n with
    | some raw => (.ok raw, next)
    | none => (.error .noSignature, next)

theorem draws (o : Ops v) (draw : R → Option (Field (width v)) × R) (n : Nat)
    (k : Key v) (msg msg' : Bytes) (rng : R) :
    Rust.sign (backend o draw n) .borrowed false k msg rng = (.error .borrowed, rng) ∧
    Rust.sign (backend o draw n) .borrowed true k msg'
      (Rust.sign (backend o draw n) .borrowed true k msg rng).2 =
      backend o draw n k msg' (draw rng).2 := by
  refine ⟨rfl, ?_⟩
  rw [forwarded, forwarded]
  have state : (backend o draw n k msg rng).2 = (draw rng).2 := by
    unfold backend
    cases h : draw rng with
    | mk entropy next =>
      cases entropy with
      | none => rfl
      | some bs => simp only; split <;> rfl
  rw [state]

def Correct (v : Variant) (tag : Nat × Nat × Bool) : Prop :=
  ∀ {R : Type} (o : Ops v) (draw : R → Option (Field (width v)) × R) (n : Nat)
    (available : Bool) (k : Key v) (msg : Bytes) (rng next : R) (out : Field (2*width v)),
    Rust.sign (backend o draw n) .borrowed available k msg rng = (.ok out, next) →
    available = true ∧ Rust.verify (checkRaw o) (publicKey o k tag.2.2) msg out.toList = true

private theorem linked (tag : Nat × Nat × Bool) (curve : tag = Rust.p384 ∨ tag = Rust.p521)
    (agreement : Agreement v) : Correct v tag := by
  intro R o draw n available k msg rng next out ok
  refine Facade.roundtrip (backend o draw n) .borrowed (publicKey o) (checkRaw o)
    ?_ tag curve available k msg rng next out ok
  intro key m state raw after h
  unfold backend at h
  cases d : draw state with
  | mk entropy next =>
    rw [d] at h
    cases entropy with
    | none => cases h
    | some bs =>
      dsimp only at h
      split at h
      · rename_i bytes signed
        cases h
        exact agreement o key m (some bs) n raw signed
      · cases h

theorem p384 : Correct .sha384 Rust.p384 :=
  linked _ (Or.inl rfl) Ecdsa.Signing.p384

theorem p521 : Correct .sha512 Rust.p521 :=
  linked _ (Or.inr rfl) Ecdsa.Signing.p521

end Facade.Signing

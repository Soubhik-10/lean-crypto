module

public import LeanCrypto.Signature

@[expose] public section
namespace Dsa
open LeanCrypto

inductive Scheme where
  | MlDsa44 | MlDsa65 | SlhDsaShake256s | SlhDsaShake256f | SlhDsaShake128s
  deriving DecidableEq

/-- Normal returns of the two Rust traits, specialized to byte messages. -/
structure Methods (S V E : Type) (w : Nat) where
  signerScheme : Scheme
  verifierScheme : Scheme
  verifyingKey : S → V
  sign : S → Bytes → Except E (Field w)
  verify : V → Bytes → Bytes → Bool

variable {S V E : Type} {w : Nat} (api : Methods S V E w) (scheme : Scheme)
  (key : S → V) (sign : S → Bytes → Bytes → Except E (Field w))
  (verify : V → Bytes → Bytes → Bytes → Bool)

/-- Equality of functions includes errors and malformed inputs. -/
def Delegates : Prop :=
  api.signerScheme = scheme ∧ api.verifierScheme = scheme ∧
  api.verifyingKey = key ∧ api.sign = (fun sk msg => sign sk msg []) ∧
  api.verify = (fun vk msg raw => verify vk msg [] raw)

theorem trait_roundtrip (delegates : Delegates api scheme key sign verify)
    {sk : S} {msg : Bytes} {raw : Field w}
    (correct : sign sk msg [] = .ok raw → verify (key sk) msg [] raw.toList = true)
    (ok : api.sign sk msg = .ok raw) :
    api.verify (api.verifyingKey sk) msg raw.toList = true := by
  obtain ⟨_, _, hk, hs, hv⟩ := delegates
  rw [hs] at ok
  rw [hv, hk]
  exact correct ok

/-- A 32-byte application digest is itself the pure-mode message. -/
theorem digest_input (digest : Field 32) (prehash : Bytes) :
    frame [] digest.toList = 0 :: 0 :: digest.toList ∧
    frame [] digest.toList ≠ 1 :: prehash := by simp [frame]

end Dsa

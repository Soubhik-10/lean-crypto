module

public import LeanCrypto.Signature

@[expose] public section
namespace Adapters.MlDsa44
open LeanCrypto

/-- Pure ML-DSA-44, FIPS 204 Table 2 and algorithms 2 and 3.
The backend below operates on the already framed message. -/
structure Message where
  context : Bytes
  text : Bytes

variable {Secret Key Signature Error : Type}
  (b : Backend Secret Key Bytes Signature Error)
  (keys : Codec Key 1312) (sigs : Codec Signature 2420) (badContext : Error)

def sign (sk : Secret) (m : Message) : Except Error (Field 2420) :=
  if m.context.length < 256 then b.signBytes sigs sk (frame m.context m.text)
  else .error badContext

def verify (pk : Bytes) (m : Message) (raw : Bytes) : Bool :=
  m.context.length < 256 && (keys.read pk).any fun k =>
    b.verifyBytes sigs k (frame m.context m.text) raw

theorem context_limit (sk : Secret) (pk raw : Bytes) (m : Message) (h : 256 ≤ m.context.length) :
    sign b sigs badContext sk m = .error badContext ∧ verify b keys sigs pk m raw = false := by
  simp [sign, verify, Nat.not_lt.mpr h]

theorem sign_failure (sk : Secret) (m : Message) (h : m.context.length < 256) (e : Error)
    (err : b.sign sk (frame m.context m.text) = .error e) :
    sign b sigs badContext sk m = .error e := by
  rw [sign, ite_eq_left h, b.failure sigs err]

theorem malformed (pk raw : Bytes) (m : Message)
    (h : keys.read pk = none ∨ sigs.read raw = none) : verify b keys sigs pk m raw = false := by
  rcases h with hk | hs
  · simp [verify, hk]
  · cases hk : keys.read pk <;> simp [verify, hk, b.malformed sigs _ _ hs]

/-- Includes public keys and signatures encoded at ML-DSA-65 widths. -/
theorem wrong_length (pk raw : Bytes) (m : Message)
    (h : pk.length ≠ 1312 ∨ raw.length ≠ 2420) : verify b keys sigs pk m raw = false :=
  malformed b keys sigs pk raw m (h.imp (keys.wrong_length) (sigs.wrong_length))

theorem verify_encoded (k : Key) (m : Message) (h : m.context.length < 256) (s : Signature) :
    verify b keys sigs (keys.encode k).toList m (sigs.encode s).toList =
      b.verify k (0 :: m.context.length.toUInt8 :: (m.context ++ m.text)) s := by
  rw [verify, keys.read_iff.mpr rfl]
  simp [h, b.verify_encoded, frame]

theorem signed_verifies (correct : b.Correct) {sk : Secret} {m : Message} {raw : Field 2420}
    (ok : sign b sigs badContext sk m = .ok raw) :
    verify b keys sigs (keys.encode (b.publicKey sk)).toList m raw.toList = true := by
  unfold sign at ok
  split at ok
  · next h =>
    rw [verify, keys.read_iff.mpr rfl]
    simp [h, b.roundtrip sigs correct ok]
  · contradiction

end Adapters.MlDsa44

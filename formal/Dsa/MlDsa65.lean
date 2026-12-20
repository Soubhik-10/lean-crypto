module

public import Dsa.Rust
public import Dsa.Ml

@[expose] public section
namespace Dsa.MlDsa65
open LeanCrypto Dsa.Ml

/-- FIPS 204 Tables 1 and 2. Public seed and packed t1, then the
signature's challenge, packed response and hint encoding. -/
theorem layout :
    32 + 320 * 6 = 1952 ∧ 48 + 32 * 20 * 5 + 55 + 6 = 3309 := by decide

variable (p : Params 1952 3309)

theorem reject_other (vk : VerifyingKey p) (msg ctx : Bytes)
    (pk : Field 1312) (sig : Field 2420) :
    tryFrom p pk.toList = .error p.badLength ∧
    verifyWithContext p vk msg ctx sig.toList = false :=
  ⟨key_wrong_length p (by simp), wrong_length p vk msg ctx (by simp)⟩

theorem roundtrip (det : p.backend.Correct) (rnd : ∀ r, (hedged p r).Correct) :
    ExportRoundtrip p :=
  export_roundtrip p det rnd

abbrev api := Rust.MlDsa65 (verifyingKey p) (signWithContext p) (verifyWithContext p)

theorem traits :
    Delegates (api p) .MlDsa65 (verifyingKey p) (signWithContext p) (verifyWithContext p) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem signer_verifies (correct : p.backend.Correct) {sk : p.Secret}
    {msg : Bytes} {raw : Field 3309} (ok : (api p).sign sk msg = .ok raw) :
    (api p).verify ((api p).verifyingKey sk) msg raw.toList = true :=
  trait_roundtrip _ _ _ _ _ (traits p) (fun h => signed_verifies p correct h) ok

end Dsa.MlDsa65

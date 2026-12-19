module

public import Dsa.Rust
public import Dsa.Slh

@[expose] public section
namespace Dsa.SlhDsaShake128s
open LeanCrypto Dsa.Slh

/-- FIPS 205 Table 2. The signature contains R, k FORS proofs and d XMSS signatures. -/
theorem layout :
    4 * 16 = 64 ∧ 2 * 16 = 32 ∧ 7 * 9 = 63 ∧
    16 * (1 + 14 * (12 + 1) + 63 + 7 * (2 * 16 + 3)) = 7856 := by decide

variable {Sig Error : Type} (b : Engine 16 7856 Sig Error)

theorem reject_other (pk : Public 16) (msg ctx raw : Bytes)
    (other : raw.length = 29792 ∨ raw.length = 49856) :
    verifyWithContext b pk msg ctx raw = false :=
  wrong_length b pk msg ctx raw (by omega)

theorem roundtrip (correct : Correct b) : Roundtrip b :=
  generated_roundtrip b correct

abbrev api := Rust.SlhDsaShake128s verifyingKey (signWithContext b) (verifyWithContext b)

theorem traits :
    Delegates (api b) .SlhDsaShake128s verifyingKey (signWithContext b) (verifyWithContext b) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem signer_verifies (correct : Correct b) {sk : Secret 16} (valid : Valid b sk)
    {msg : Bytes} {raw : Field 7856} (ok : (api b).sign sk msg = .ok raw) :
    (api b).verify ((api b).verifyingKey sk) msg raw.toList = true :=
  trait_roundtrip _ _ _ _ _ (traits b) (fun h => signed_verifies b correct valid h) ok

end Dsa.SlhDsaShake128s

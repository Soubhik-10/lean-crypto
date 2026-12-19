module

public import Dsa.Rust
public import Dsa.Slh

@[expose] public section
namespace Dsa.SlhDsaShake256f
open LeanCrypto Dsa.Slh

/-- FIPS 205 Table 2. The signature contains R, k FORS proofs and d XMSS signatures. -/
theorem layout :
    4 * 32 = 128 ∧ 2 * 32 = 64 ∧ 17 * 4 = 68 ∧
    32 * (1 + 35 * (9 + 1) + 68 + 17 * (2 * 32 + 3)) = 49856 := by decide

variable {Sig Error : Type} (b : Engine 32 49856 Sig Error)

theorem reject_other (pk : Public 32) (msg ctx raw : Bytes)
    (other : raw.length = 29792 ∨ raw.length = 7856) :
    verifyWithContext b pk msg ctx raw = false :=
  wrong_length b pk msg ctx raw (by omega)

theorem roundtrip (correct : Correct b) : Roundtrip b :=
  generated_roundtrip b correct

abbrev api := Rust.SlhDsaShake256f verifyingKey (signWithContext b) (verifyWithContext b)

theorem traits :
    Delegates (api b) .SlhDsaShake256f verifyingKey (signWithContext b) (verifyWithContext b) :=
  ⟨rfl, rfl, rfl, rfl, rfl⟩

theorem signer_verifies (correct : Correct b) {sk : Secret 32} (valid : Valid b sk)
    {msg : Bytes} {raw : Field 49856} (ok : (api b).sign sk msg = .ok raw) :
    (api b).verify ((api b).verifyingKey sk) msg raw.toList = true :=
  trait_roundtrip _ _ _ _ _ (traits b) (fun h => signed_verifies b correct valid h) ok

end Dsa.SlhDsaShake256f

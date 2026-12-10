module
public import RustCrypto.Wots.Avx2.Read
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2

/-- The SIMD reader consumes 648 bytes on success and every available complete node on short input. -/
@[step] theorem read_window_total_spec (reader : Slice U8) :
    lean_sphincs.wots.read_window reader ⦃ out =>
      out.2.val = reader.val.drop (18 * min 36 (reader.val.length / 18)) ∧
      match out.1 with
      | none => reader.val.length < 648
      | some values => 648 ≤ reader.val.length ∧ ∀ j < 36,
        (values[j]!).val = (reader.val.drop (18*j)).take 18 ⦄ := by
  unfold lean_sphincs.wots.read_window
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  step with read_window_loop_spec reader _
  exact ⟨by assumption,by assumption⟩
end RustCrypto.WotsAvx2

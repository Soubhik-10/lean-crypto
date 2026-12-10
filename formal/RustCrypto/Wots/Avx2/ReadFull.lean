module
public import RustCrypto.Wots.Avx2.Read
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2

/-- Each valid lane receives its next 18 bytes, and a short final window keeps its other lanes zero. -/
@[step] theorem read_window_total_spec (reader : Slice U8) (count : Usize) (hc : count.val ≤ 16) :
    lean_sphincs.wots.read_window reader count ⦃ out =>
      out.2.val = reader.val.drop (18 * min count.val (reader.val.length / 18)) ∧
      match out.1 with
      | none => reader.val.length < 18 * count.val
      | some values => 18 * count.val ≤ reader.val.length ∧ ∀ j < 16,
        (values[j]!).val = if j < count.val then (reader.val.drop (18*j)).take 18 else List.replicate 18 0#u8 ⦄ := by
  unfold lean_sphincs.wots.read_window
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, bind_ok]
  step with read_window_loop_spec reader count _ hc as ⟨o, remaining, hremaining, ho⟩
  refine ⟨hremaining, ?_⟩
  cases o with
  | none => exact ho
  | some vals =>
    refine ⟨ho.1, ?_⟩
    intro j hj
    have hzero : ((Aeneas.Std.Array.repeat 16#usize (Aeneas.Std.Array.repeat 18#usize 0#u8))[j]!).val =
        List.replicate 18 0#u8 := by
      rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ j (by simpa using hj)]
      simp only [Aeneas.Std.Array.repeat_val, List.getElem_replicate]
      rfl
    simpa only [hzero] using ho.2 j hj
end RustCrypto.WotsAvx2

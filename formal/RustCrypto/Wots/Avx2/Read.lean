module
public import RustCrypto.Serialization.Parser
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
abbrev Window := Aeneas.Std.Array (Aeneas.Std.Array U8 18#usize) 36#usize

private theorem window_body (reader : Slice U8) (lane : Usize) (nodes : Window)
    (hl : lane.val < 36) (hr : 18 ≤ reader.val.length) :
    lean_sphincs.wots.read_window_loop.body reader nodes lane ⦃ out =>
      match out with
      | .cont (next, values, j) =>
        next.val = reader.val.drop 18 ∧ values = nodes.set lane (RustParser.readPrefix 18#usize reader hr) ∧
          j.val = lane.val + 1
      | .done _ => False ⦄ := by
  unfold lean_sphincs.wots.read_window_loop.body
  have hb : lane < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
  simp only [ite_eq_left hb, RustParser.take_success 18#usize reader hr, Aeneas.Std.uncurry,
    bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch, alloy_primitives.bits.fixed.FixedBytes.new]
  step*
  exact ⟨by simp [RustParser.readSuffix], a_post, lane1_post⟩

/-- The window parser consumes every complete node before a short read and leaves the incomplete bytes. -/
@[step] theorem read_window_loop_spec (reader : Slice U8) (initial : Window) :
    lean_sphincs.wots.read_window_loop reader initial 0#usize ⦃ out =>
      out.2.val = reader.val.drop (18 * min 36 (reader.val.length / 18)) ∧
      match out.1 with
      | none => reader.val.length < 18 * 36
      | some values => 18 * 36 ≤ reader.val.length ∧ ∀ j < 36,
        (values[j]!).val = (reader.val.drop (18*j)).take 18 ⦄ := by
  unfold lean_sphincs.wots.read_window_loop
  apply loop.spec_decr_nat
    (fun s : Slice U8 × Window × Usize => 36 - s.2.2.val)
    (fun s => s.2.2.val ≤ 36 ∧ 18*s.2.2.val ≤ reader.val.length ∧
      s.1.val = reader.val.drop (18*s.2.2.val) ∧ ∀ j < 36,
        (s.2.1[j]!).val = if j < s.2.2.val then (reader.val.drop (18*j)).take 18 else (initial[j]!).val)
  · rintro ⟨r, nodes, lane⟩ ⟨hl, hlen, hreader, hnodes⟩
    dsimp only at hl hlen hreader hnodes
    by_cases hmore : lane.val < 36
    · by_cases hroom : 18 ≤ r.val.length
      · apply WP.spec_mono (window_body r lane nodes hmore hroom)
        intro out hout
        cases out with
        | done => exact False.elim hout
        | cont value =>
          rcases value with ⟨next, vals, j⟩
          rcases hout with ⟨hr, hv, hj⟩
          dsimp only
          have hremaining := congrArg List.length hreader
          simp only [List.length_drop] at hremaining
          refine ⟨⟨by omega, by omega, ?_, ?_⟩, by omega⟩
          · rw [hr, hreader, List.drop_drop, hj]
            congr 1
          · intro k hk
            rw [hv, hj]
            by_cases hkeq : k = lane.val
            · subst k
              rw [Aeneas.Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨rfl, by simpa using hk⟩]
              simp [RustParser.readPrefix, hreader]
            · rw [Aeneas.Std.Array.getElem!_Nat_set_ne _ _ _ _ (Ne.symm hkeq), hnodes k hk]
              have heq : k < lane.val + 1 ↔ k < lane.val := by omega
              simp only [heq]
      · have hb : lane < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
        have hshort : r.val.length < (18#usize).val := by change r.val.length < 18; omega
        simp only [lean_sphincs.wots.read_window_loop.body, ite_eq_left hb, RustParser.take_failure _ _ hshort,
          Aeneas.Std.uncurry, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        have hremaining := congrArg List.length hreader
        simp only [List.length_drop] at hremaining
        have hd : min 36 (reader.val.length / 18) = lane.val := by omega
        exact ⟨by simpa only [hd] using hreader, by omega⟩
    · have hdone : lane.val = 36 := by omega
      have hb : ¬ lane < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      simp only [lean_sphincs.wots.read_window_loop.body, ite_eq_right hb, WP.spec_ok]
      have hd : min 36 (reader.val.length / 18) = lane.val := by omega
      exact ⟨by simpa only [hd] using hreader, by omega, by intro j hj; simpa only [hdone,ite_eq_left hj] using hnodes j hj⟩
  · simp

end RustCrypto.WotsAvx2

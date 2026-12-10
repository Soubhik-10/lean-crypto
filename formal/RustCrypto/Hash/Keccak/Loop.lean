module
public import RustCrypto.Hash.Keccak.Bridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Permutation
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384

theorem suffix_step (round : Nat) (hr : round < 24) :
    Batching.KeccakModel.indices.drop round =
      ⟨round, hr⟩ :: Batching.KeccakModel.indices.drop (round + 1) := by
  interval_cases round <;> rfl

private theorem last_index : lean_sphincs.hash.batch.ROUNDS - 1#usize = ok 23#usize := by
  simp only [lean_sphincs.hash.batch.ROUNDS]
  change UScalar.sub 24#usize 1#usize = ok 23#usize
  simp [UScalar.sub]
  apply UScalar.eq_of_val_eq
  rcases System.Platform.numBits_eq with hp | hp <;> simp [UScalar.val, hp]

private theorem constant_at (i : Usize) (hi : i.val < 24) :
    Aeneas.Std.Array.index_usize RustCrypto.RoundConstants.constantArray i =
      ok (RustCrypto.RoundConstants.constantArray[i.val]!) := by
  have h : i.val < RustCrypto.RoundConstants.constantArray.val.length := by simpa using hi
  simp only [Aeneas.Std.Array.index_usize, Aeneas.Std.Array.getElem?_Usize_eq,
    Aeneas.Std.Array.getElem!_Nat_eq, getElem?_pos RoundConstants.constantArray.val i.val h, getElem!_pos RoundConstants.constantArray.val i.val h]

/-- The middle loop leaves one final round to complete the permutation. -/
@[step] theorem permute_loop_spec (state : State) (round : Usize) (hr : round.val ≤ 23) :
    lean_sphincs.hash.batch.permute_loop RustCrypto.RoundConstants.constantArray state round ⦃ out =>
      Batching.KeccakModel.round 23 (asModel out) =
        Batching.KeccakModel.rounds (Batching.KeccakModel.indices.drop round.val) (asModel state) ⦄ := by
  let expected := Batching.KeccakModel.rounds (Batching.KeccakModel.indices.drop round.val)
    (asModel state)
  unfold lean_sphincs.hash.batch.permute_loop
  apply loop.spec_decr_nat
    (fun current : State × Usize => 23 - current.2.val)
    (fun current : State × Usize => current.2.val ≤ 23 ∧
      expected = Batching.KeccakModel.rounds (Batching.KeccakModel.indices.drop current.2.val)
        (asModel current.1))
  · rintro ⟨current, cr⟩ ⟨hcr, hmodel⟩
    dsimp only at hcr hmodel ⊢
    by_cases hrun : cr.val < 23
    · have hbranch : cr < 23#usize := by scalar_tac
      have hi : cr.val < 24 := by omega
      simp only [lean_sphincs.hash.batch.permute_loop.body, last_index, bind_ok, ite_eq_left hbranch,
        constant_at cr hi]
      step with round_once_spec current _ as ⟨next, hnext⟩
      step as ⟨nextRound, hround⟩
      refine ⟨by scalar_tac, ?_, by scalar_tac⟩
      have hindex : nextRound.val = cr.val + 1 := by scalar_tac
      rw [hmodel, suffix_step cr.val hi, hnext, hindex, asModel_round ⟨cr.val, hi⟩ current]
      rfl
    · have hstop : ¬ cr < 23#usize := by scalar_tac
      have hdone : cr.val = 23 := by omega
      simp only [lean_sphincs.hash.batch.permute_loop.body, last_index, bind_ok,
        ite_eq_right hstop, WP.spec_ok]
      simpa [expected, hdone, Batching.KeccakModel.indices, Batching.KeccakModel.rounds] using hmodel.symm
  · exact ⟨hr, rfl⟩

private theorem model_first (state : Batching.KeccakModel.State width) :
    Batching.KeccakModel.rounds (Batching.KeccakModel.indices.drop 1) (Batching.KeccakModel.round 0 state) = Batching.KeccakModel.permute state := by
  have hi : Batching.KeccakModel.indices = (0 : Fin 24) :: Batching.KeccakModel.indices.drop 1 := rfl
  exact (List.foldl_cons (f := fun s ir => Batching.KeccakModel.round ir s) (a := 0) (l := Batching.KeccakModel.indices.drop 1) (b := state)).symm.trans (congrArg (fun schedule => Batching.KeccakModel.rounds schedule state) hi.symm)

/-- All 24 source SIMD rounds terminate and equal the EthLib-linked permutation model. -/
@[step] theorem permute_spec (state : State) :
    lean_sphincs.hash.batch.permute state ⦃ out =>
      asModel out = Batching.KeccakModel.permute (asModel state) ⦄ := by
  unfold lean_sphincs.hash.batch.permute
  step with RustCrypto.RoundConstants.round_table_exact_spec as ⟨table, ht⟩
  subst table
  simp only [constant_at 0#usize (by decide), bind_ok]
  step with round_once_spec state _ as ⟨first, hfirst⟩
  step with permute_loop_spec first 1#usize (by decide) as ⟨middle, hmiddle⟩
  simp only [last_index, bind_ok, constant_at 23#usize (by decide)]
  step with round_once_spec middle _ as ⟨last, hlast⟩
  rw [hlast, show asModel (roundModel RoundConstants.constantArray[23]! middle) = Batching.KeccakModel.round 23 (asModel middle) from asModel_round 23 middle, hmiddle, hfirst, show asModel (roundModel RoundConstants.constantArray[0]! state) = Batching.KeccakModel.round 0 (asModel state) from asModel_round 0 state]
  exact model_first (asModel state)

/-- The complete source SIMD permutation equals EthLib independently in every lane. -/
@[step] theorem permute_ethlib_spec (state : State) :
    lean_sphincs.hash.batch.permute state ⦃ out => ∀ lane,
      Batching.KeccakModel.project (asModel out) lane =
        EthLib.Cryptography.Hash.Keccak.keccakF
          (Batching.KeccakModel.project (asModel state) lane) ⦄ := by
  apply WP.spec_mono (permute_spec state)
  intro out hout lane
  rw [hout, Batching.KeccakModel.project_permute]

end RustCrypto.Permutation

module
public import RustCrypto.Signing.Parallel.Forest.Body
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open ForsSigning (asBytes encodedPrefix rootsPrefix opening)
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Completed tree openings and roots are consumed in their canonical index order. -/
@[step] theorem loop_spec (trees : Trees) (roots : List U8)
    (serialized : Aeneas.Std.Array U8 4224#usize) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (idx : Nat) (digest : Aeneas.Std.Array U8 34#usize)
    (hcorrect : InputsCorrect trees seed secret idx digest) :
    lean_sphincs.signing_tasks.fors_finish_loop trees roots serialized 0#usize ⦃ out =>
      asBytes out.2.val = encodedPrefix seed secret idx digest 24 ++ (asBytes serialized.val).drop 4224 ∧
      asBytes out.1 = asBytes roots ++ rootsPrefix seed secret idx digest 24 ⦄ := by
  unfold lean_sphincs.signing_tasks.fors_finish_loop
  apply loop.spec_decr_nat
    (fun state : List U8 × Aeneas.Std.Array U8 4224#usize × Usize => 24-state.2.2.val)
    (invariant seed secret idx digest serialized roots)
  · rintro ⟨currentRoots,currentBytes,currentIndex⟩ ⟨hcount,hbytes,hroots⟩
    dsimp only at hcount hbytes hroots
    dsimp only
    by_cases hrun : currentIndex.val < 24
    · apply WP.spec_mono
        (body_spec trees currentRoots currentBytes currentIndex seed secret idx digest hcorrect hrun)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextRoots,nextBytes,nextIndex⟩
        rcases hresult with ⟨hindex,hnextBytes,hnextRoots⟩
        have hencodedLen : (EthLib.Cryptography.Sphincs.treeOpeningBytes
            (opening seed secret idx digest ⟨currentIndex.val,hrun⟩).1).toList.length = 176 := Vector.length_toList
        have hpLen : (encodedPrefix seed secret idx digest currentIndex.val).length = 176*currentIndex.val := by
          simpa only [Nat.mul_comm] using ForsSigning.encoded_length seed secret idx digest currentIndex.val hcount
        have hend : 176*(currentIndex.val+1) = 176*currentIndex.val+
            (EthLib.Cryptography.Sphincs.treeOpeningBytes
              (opening seed secret idx digest ⟨currentIndex.val,hrun⟩).1).toList.length := by
          rw [hencodedLen]
          omega
        have hfinalBytes : asBytes nextBytes.val = encodedPrefix seed secret idx digest (currentIndex.val+1) ++
            (asBytes serialized.val).drop (176*(currentIndex.val+1)) := by
          rw [hnextBytes,hend,hbytes,OrderedPrefix.replace_next _ _ _ _ hpLen]
          rw [←ForsSigning.encoded_succ seed secret idx digest currentIndex.val hrun,←hend]
        have hfinalRoots : asBytes nextRoots = asBytes roots ++ rootsPrefix seed secret idx digest (currentIndex.val+1) := by
          rw [hnextRoots,hroots,List.append_assoc,←ForsSigning.roots_succ seed secret idx digest currentIndex.val hrun]
        constructor
        · dsimp only [invariant]
          rw [hindex]
          exact ⟨by omega,hfinalBytes,hfinalRoots⟩
        · dsimp only
          rw [hindex]
          omega
    · have hstop : ¬currentIndex < lean_sphincs.params.FORS_TREES := by
        simp only [lean_sphincs.params.FORS_TREES]
        scalar_tac
      have hc : currentIndex.val = 24 := by omega
      simp only [lean_sphincs.signing_tasks.fors_finish_loop.body,ite_eq_right hstop,WP.spec_ok]
      exact ⟨by simpa only [hc,Nat.reduceMul] using hbytes,by simpa only [hc] using hroots⟩
  · change invariant seed secret idx digest serialized roots (roots,serialized,0#usize)
    refine ⟨by scalar_tac,?_,?_⟩
    · change asBytes serialized.val = encodedPrefix seed secret idx digest 0 ++ (asBytes serialized.val).drop 0
      simp only [encodedPrefix,OrderedPrefix.prefix_zero,List.nil_append,List.drop_zero]
    · change asBytes roots = asBytes roots ++ rootsPrefix seed secret idx digest 0
      simp only [rootsPrefix,OrderedPrefix.prefix_zero,List.append_nil]

end RustCrypto.ParallelForest

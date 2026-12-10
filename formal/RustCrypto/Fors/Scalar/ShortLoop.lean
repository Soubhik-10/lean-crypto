module
public import RustCrypto.Fors.Scalar.ShortBody
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.ForsBatch
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

def shortInvariant (reader : Slice U8) (seed : Node) (idx : Sphincs.Index)
    (state : Address × Slice U8 × List U8 × Usize) : Prop :=
  state.2.2.2.val ≤ 28 ∧ 198*state.2.2.2.val ≤ reader.val.length ∧
  state.2.1.val = reader.val.drop (198*state.2.2.2.val) ∧
  ForsBatch.forsFrame state.1 seed idx

@[step] theorem short_loop_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) (hreader : reader.val.length < 5544)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees_loop address reader (ForsDigest.digestBytes digest) roots 0#usize ⦃ out =>
      out.1 = none ∧ ForsBatch.forsFrame out.2.1 seed idx ∧
      out.2.2.1.val = reader.val.drop (18*(reader.val.length/18)) ⦄ := by
  unfold lean_sphincs.fors.recover_trees_loop
  apply loop.spec_decr_nat
    (fun state : Address × Slice U8 × List U8 × Usize => 28-state.2.2.2.val)
    (shortInvariant reader seed idx)
  · rintro ⟨currentAddress,currentReader,currentRoots,currentIndex⟩ hinv
    rcases hinv with ⟨hcount,hconsumed,hread,hcurrentFrame⟩
    dsimp only at hcount hconsumed hread hcurrentFrame
    dsimp only
    have hrun : currentIndex.val < 28 := by omega
    have hremaining : currentReader.val.length = reader.val.length-198*currentIndex.val := by rw [hread,List.length_drop]
    by_cases hsmall : currentReader.val.length < 198
    · apply WP.spec_mono (body_short_spec currentAddress currentReader currentRoots digest seed idx currentIndex hrun hsmall hcurrentFrame)
      intro result hresult
      cases result with
      | cont value => exact False.elim hresult
      | done value =>
        rcases value with ⟨status,nextAddress,remaining,nextRoots⟩
        rcases hresult with ⟨hstatus,hnextFrame,hnextReader,hnextRoots⟩
        refine ⟨hstatus,hnextFrame,?_⟩
        rw [hnextReader,hread,List.length_drop,List.drop_drop]
        have hc : 198*currentIndex.val+18*((reader.val.length-198*currentIndex.val)/18) = 18*(reader.val.length/18) := by omega
        rw [hc]
    · apply WP.spec_mono (body_spec currentAddress currentReader currentRoots digest seed idx currentIndex hrun (by omega) hcurrentFrame)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress,nextReader,nextRoots,nextIndex⟩
        rcases hresult with ⟨hindex,hnextReader,hnextFrame,root,hroot,hnextRoots⟩
        have hnewReader : nextReader.val = reader.val.drop (198*nextIndex.val) := by
          rw [hnextReader,hread,List.drop_drop,hindex]
          congr 1
        dsimp only
        constructor
        · dsimp only [shortInvariant]
          exact ⟨by omega,by omega,hnewReader,hnextFrame⟩
        · rw [hindex]
          omega
  · change shortInvariant reader seed idx (address,reader,roots,0#usize)
    have hz : (0#usize).val = 0 := rfl
    refine ⟨by scalar_tac,?_,?_,hframe⟩
    · simp only [hz,Nat.mul_zero,Nat.zero_le]
    · simp only [hz,Nat.mul_zero,List.drop_zero]

end RustCrypto.ForsScalar

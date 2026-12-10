module
public import RustCrypto.Fors.Scalar.Body
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsScalar
open RustCrypto.WotsChain RustCrypto.ForsBatch RustCrypto.Climb RustCrypto.TweakableBridge

private theorem recover_short (fuel level : Nat) (address : Address) (reader : Slice U8) (position : U32)
    (node seed : Node) (idx : Sphincs.Index) (hshort : reader.val.length < 18*fuel)
    (hf : forsFrame address seed idx) :
    let out := recover fuel level address reader position node
    out.1 = none ∧ forsFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop (18*(reader.val.length/18)) := by
  induction fuel generalizing level address reader position node with
  | zero => omega
  | succ fuel ih =>
    let current := positioned address (stepWord (level+1)) (halfPosition position)
    have hc : forsFrame current seed idx := positioned_frame _ _ _ _ _ hf
    by_cases h : 18 ≤ reader.val.length
    · let sib := RustParser.readPrefix 18#usize reader h
      let next := parentStep current position node sib
      let remaining := RustParser.readSuffix 18#usize reader
      have hrem : remaining.val = reader.val.drop 18 := by
        simp [remaining, RustParser.readSuffix]
      have hn : forsFrame next.2 seed idx := by
        unfold forsFrame at hc ⊢
        rw [← hc]
        simp only [next, parentStep, parentBytes, Aeneas.Std.Array.from_val, parent_input_layout]
        simp [List.take_append, List.take_take]
      have hi := ih (level+1) next.2 remaining (halfPosition position) next.1
        (by rw [hrem, List.length_drop]; omega) hn
      simp only [recover, dite_eq_left h]
      refine ⟨hi.1,hi.2.1,hi.2.2.trans ?_⟩
      rw [hrem, List.drop_drop, List.length_drop]
      exact congrArg (fun n => reader.val.drop n) (by omega)
    · simp only [recover, dite_eq_right h]
      exact ⟨True.intro,hc,by rw [show reader.val.length / 18 = 0 by omega, Nat.mul_zero, List.drop_zero]⟩

@[step] theorem body_short_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) (index : Usize)
    (hi : index.val < 28) (hr : reader.val.length < 198) (hf : forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees_loop.body (ForsDigest.digestBytes digest) address reader roots index ⦃ out =>
      match out with
      | .cont _ => False
      | .done (status,next,remaining,nextRoots) => status = none ∧ forsFrame next seed idx ∧
        remaining.val = reader.val.drop (18*(reader.val.length/18)) ∧ nextRoots = roots ⦄ := by
  unfold lean_sphincs.fors.recover_trees_loop.body
  have hrun : index < lean_sphincs.params.FORS_TREES := by simp only [lean_sphincs.params.FORS_TREES]; scalar_tac
  simp only [ite_eq_left hrun,lean_sphincs.params.FORS_HEIGHT]
  step with ForsDigest.leaf_position_statement_spec digest index hi as ⟨pos,hpos⟩
  step with set_position_spec address 0#u32 pos as ⟨current,hcurrent⟩
  have hc : current = positioned address 0#u32 pos := by
    apply Aeneas.Std.Array.ext
    simpa only [positioned,Aeneas.Std.Array.from_val] using hcurrent
  have hframe : forsFrame current seed idx := hc ▸ positioned_frame address seed idx 0#u32 pos hf
  by_cases hsmall : reader.val.length < 18
  · rw [RustParser.take_failure 18#usize reader (by scalar_tac)]
    simp only [Aeneas.Std.uncurry,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,WP.spec_ok]
    exact ⟨True.intro,hframe,by rw [show reader.val.length / 18 = 0 by omega,Nat.mul_zero,List.drop_zero],True.intro⟩
  · have hread : (18#usize).val ≤ reader.val.length := by scalar_tac
    rw [RustParser.take_success 18#usize reader hread]
    simp only [Aeneas.Std.uncurry,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch]
    step with hash_node_spec current (RustParser.readPrefix 18#usize reader hread) as ⟨node,next,hnode,hnext⟩
    have hn : forsFrame next seed idx := by
      unfold forsFrame at hframe ⊢
      rw [← hframe, hnext]
      simp [List.setSlice!, List.take_append, List.take_of_length_le, List.take_take]
    let rem := RustParser.readSuffix 18#usize reader
    have hrval : rem.val = reader.val.drop 18 := by simp [rem,RustParser.readSuffix]
    step with Climb.climb_spec next rem pos 10#u32 node as ⟨status,after,remaining,hclimb⟩
    have hs := recover_short 10 0 next rem pos node seed idx (by rw [hrval,List.length_drop]; omega) hn
    change (status,after,remaining) = Climb.recover 10 0 next rem pos node at hclimb
    rw [← hclimb] at hs
    obtain ⟨rfl,hf',hremain⟩ := hs
    simp only [bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,WP.spec_ok]
    refine ⟨True.intro,hf',hremain.trans ?_,True.intro⟩
    rw [hrval, List.drop_drop, List.length_drop]
    exact congrArg (fun n => reader.val.drop n) (by omega)

end RustCrypto.ForsScalar
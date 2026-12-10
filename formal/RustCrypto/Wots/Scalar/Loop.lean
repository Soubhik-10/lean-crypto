module
public import RustCrypto.Wots.Scalar.Body
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

/-- The scalar recovery loop appends the statement's endpoints in chain order, stopping at the first missing node. -/
@[step] theorem scalar_loop_spec (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : List Nat) (seed : Node) (layer tree leaf : Nat) (hdigits : digitRelation digits word)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    let count := min 36 (reader.val.length / 18)
    lean_sphincs.wots.recover_chains_loop address reader digits ends 0#usize ⦃ out =>
      out.1 = (if count = 36 then some () else none) ∧ out.2.1.val.take 32 = address.val.take 32 ∧
      out.2.2.1.val = reader.val.drop (18*count) ∧
      out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endsBefore (endVector reader.val word seed layer tree leaf) count ⦄ := by
  let roots := endVector reader.val word seed layer tree leaf
  dsimp only
  unfold lean_sphincs.wots.recover_chains_loop
  apply loop.spec_decr_nat
    (fun s : Address × Slice U8 × List U8 × Usize => 36-s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ 36 ∧ 18*s.2.2.2.val ≤ reader.val.length ∧
      s.1.val.take 32 = address.val.take 32 ∧ s.2.1.val = reader.val.drop (18*s.2.2.2.val) ∧
      s.2.2.1.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endsBefore roots s.2.2.2.val)
  · rintro ⟨a, r, e, i⟩ ⟨hi, hlen, ha, hr, he⟩
    dsimp only at hi hlen ha hr he
    have hremaining := congrArg List.length hr
    simp only [List.length_drop] at hremaining
    by_cases hrun : i.val < 36
    · have hbranch : i < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      by_cases hroom : 18 ≤ r.val.length
      · apply WP.spec_mono (scalar_body_spec a r e digits word seed layer tree leaf i hrun hroom hdigits (ha.trans hhead))
        intro out hout
        cases out with
        | done => exact False.elim hout
        | cont state =>
          rcases state with ⟨a',r',e',j⟩
          rcases hout with ⟨hj, hr', ha', he'⟩
          dsimp only
          refine ⟨⟨by omega, by omega, ha'.trans ha, ?_, ?_⟩, by omega⟩
          · rw [hr', hr, List.drop_drop, hj]
            congr 1
          · let ix : Fin 36 := ⟨i.val,hrun⟩
            have hb : nativeNode (RustParser.readPrefix 18#usize r hroom) =
                (((reader.val.drop (18*i.val)).take 18).map (fun b => UInt8.ofBitVec b.bv)) := by
              rw [nativeNode,native_list,RustParser.readPrefix,Aeneas.Std.Array.from_val,hr]
              rfl
            rw [he',he,hb,hj]
            change (_ ++ endsBefore roots ix.val) ++ roots ix = _ ++ endsBefore roots (ix.val+1)
            rw [ends_before_succ roots ix]
            rw [List.append_assoc]
      · have hshort : r.val.length < (18#usize).val := by change r.val.length < 18; omega
        simp only [lean_sphincs.wots.recover_chains_loop.body, ite_eq_left hbranch,
          RustParser.take_failure _ _ hshort, Aeneas.Std.uncurry, bind_ok,
          core.option.Option.Insts.CoreOpsTry_traitTry.branch,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        have hcount : min 36 (reader.val.length/18) = i.val := by omega
        simp only [hcount, ite_eq_right (show i.val ≠ 36 by omega), true_and]
        exact ⟨ha, hr, he⟩
    · have hd : i.val = 36 := by omega
      have hstop : ¬ i < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      have hcount : min 36 (reader.val.length/18) = i.val := by omega
      simp only [lean_sphincs.wots.recover_chains_loop.body, ite_eq_right hstop, WP.spec_ok,
        hcount, ite_eq_left hd, true_and]
      exact ⟨ha, hr, he⟩
  · simp [endsBefore]
end RustCrypto.WotsRecover

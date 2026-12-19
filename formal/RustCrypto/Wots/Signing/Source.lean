module
public import RustCrypto.Wots.Source
public import RustCrypto.Wots.Encoding.CounterSearch
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSignSource
open RustCrypto.WotsChain
open Implementation.Shake256 (Reader)
set_option maxHeartbeats 125000
abbrev Digits := Aeneas.Std.Array U8 36#usize

def signStep (address : Address) (reader : Reader) (digits : Digits) (chain : Nat) : Node × Address :=
  walk (digits[chain]!).val 0 (stepWord chain) address (WotsSource.streamNode reader)

@[step] theorem body_spec (address : Address) (reader : Reader) (digits : Digits)
    (output : Slice U8) (chain : Usize) (hrun : chain.val < 36) (hout : 652 ≤ output.val.length) :
    lean_sphincs.wots.sign_loop.body digits address output reader chain ⦃ out =>
      match out with
      | .cont (nextAddress, nextOutput, nextReader, nextChain) =>
        nextChain.val = chain.val + 1 ∧ nextAddress = (signStep address reader digits chain.val).2 ∧
        nextOutput.val = output.val.setSlice! (4+chain.val*18) (signStep address reader digits chain.val).1.val ∧
        nextReader = {reader with offset := reader.offset + 18}
      | .done _ => False ⦄ := by
  unfold lean_sphincs.wots.sign_loop.body
  simp only [lean_sphincs.params.WOTS_CHAINS, lean_sphincs.params.NODE_BYTES,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, alloy_primitives.bits.fixed.FixedBytes.new]
  have hbranch : chain < 36#usize := by scalar_tac
  simp only [ite_eq_left hbranch]
  step*
  · scalar_tac
  · have hi : i = stepWord chain.val := by
      apply UScalar.eq_of_val_eq
      simp only [i_post, UScalar.cast_val_eq, stepWord]
      rfl
    have ha : a = WotsSource.streamNode reader := by
      apply Aeneas.Std.Array.ext
      simpa only [WotsSource.streamNode, Aeneas.Std.Array.from_val] using a_post
    have hd : i1 = digits[chain.val]! := by
      rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos digits.val chain.val (by scalar_tac)]
      exact i1_post
    have hn : (node1, address1) = signStep address reader digits chain.val := by
      simpa only [signStep, hi, hd, ha, Nat.sub_zero] using node1_post
    refine ⟨i4_post, congrArg Prod.snd hn, ?_, ?_⟩
    · rw [s_post2, s2_post]
      simpa [i3_post, i2_post] using congrArg (fun next : Node × Address =>
        output.val.setSlice! (4+chain.val*18) next.1.val) hn
    · simp_all [Implementation.Shake256.read_cursor]

@[irreducible] def signCollect (digits : Digits) : Nat → Nat → Address → List U8 → Reader → Address × List U8
  | 0, _, address, output, _ => (address, output)
  | fuel+1, chain, address, output, reader =>
    let next := signStep address reader digits chain
    signCollect digits fuel (chain+1) next.2 (output.setSlice! (4+chain*18) next.1.val)
      {reader with offset := reader.offset + 18}

/-- The source signs each digit with the next 18-byte secret and writes its chain result at the wire offset. -/
@[step] theorem loop_spec (address : Address) (reader : Reader) (digits : Digits)
    (output : Slice U8) (chain : Usize) (hout : 652 ≤ output.val.length) :
    lean_sphincs.wots.sign_loop address output digits reader chain ⦃ out =>
      (out.1, out.2.val) = signCollect digits (36-chain.val) chain.val address output.val reader ⦄ := by
  let expected := signCollect digits (36-chain.val) chain.val address output.val reader
  unfold lean_sphincs.wots.sign_loop
  apply loop.spec_decr_nat
    (fun state : Address × Slice U8 × Reader × Usize => 36-state.2.2.2.val)
    (fun state : Address × Slice U8 × Reader × Usize =>
      652 ≤ state.2.1.val.length ∧ expected =
        signCollect digits (36-state.2.2.2.val) state.2.2.2.val state.1 state.2.1.val state.2.2.1)
  · rintro ⟨currentAddress, currentOutput, currentReader, currentChain⟩ ⟨hlen, hmodel⟩
    dsimp only at hlen hmodel ⊢
    by_cases hrun : currentChain.val < 36
    · apply WP.spec_mono (body_spec currentAddress currentReader digits currentOutput currentChain hrun hlen)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress, nextOutput, nextReader, nextChain⟩
        rcases hresult with ⟨hc, ha, ho, hr⟩
        refine ⟨⟨?_, ?_⟩, by scalar_tac⟩
        · simpa only [ho, List.length_setSlice!] using hlen
        · rw [hmodel]
          have hf : 36-currentChain.val = (36-(currentChain.val+1))+1 := by omega
          rw [hf, signCollect]
          simp only [hc, ha, ho, hr]
    · have hstop : ¬ currentChain < lean_sphincs.params.WOTS_CHAINS := by
        simp only [lean_sphincs.params.WOTS_CHAINS]
        scalar_tac
      have hz : 36-currentChain.val = 0 := by omega
      simp only [lean_sphincs.wots.sign_loop.body, ite_eq_right hstop, WP.spec_ok]
      simpa only [hz, signCollect] using hmodel.symm
  · exact ⟨hout,rfl⟩

/-- The translated signer returns the first accepted counter and all 36 chain outputs, or exhausts the limit. -/
@[step] theorem sign_spec (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (pair : U32) (message : Node) (output : Slice U8) (limit : U64) (hout : 652 ≤ output.val.length) :
    lean_sphincs.wots.sign address seed pair message output limit ⦃ out =>
      let initial := WotsSource.domain address 7#u32 pair
      match CounterSearch.search (initial.val.take 40) message 0 limit.val with
      | none => out.1 = none ∧ out.2.2 = output ∧ out.2.1.val.take 40 = initial.val.take 40
      | some (counter, digits) => out.1 = some () ∧ ∃ searched : Address,
          searched.val.take 40 = initial.val.take 40 ∧ (out.2.1, out.2.2.val) =
            signCollect digits 36 0 (WotsSource.domain (WotsSource.prfAddress searched pair) 0#u32 pair)
              (output.val.setSlice! 0 (core.num.U32.to_be_bytes counter).val) (WotsSource.chainReader searched seed pair) ⦄ := by
  unfold lean_sphincs.wots.sign
  simp only [lean_sphincs.wots.WOTS_ENCODING]
  step with WotsSource.domain_spec
  step with CounterSearch.find_encoding_spec
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  cases ho : o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    step*
  | some value =>
    rcases value with ⟨counter, digits⟩
    step*
    have hs := o_post.symm.trans ho
    rw [address1_post] at hs
    rw [hs]
    refine ⟨address2, ?_, ?_⟩
    · simpa only [address1_post] using o_post1
    · have ha : a = core.num.U32.to_be_bytes counter := by
        apply Aeneas.Std.Array.ext
        simpa only [core.num.U32.to_be_bytes, Aeneas.Std.Array.from_val] using a_post
      simpa only [s_post2, s2_post, s1_post, ha, secrets_post, address3_post, Nat.sub_zero, Aeneas.Std.Array.to_slice, Slice.from_val] using address4_post

end RustCrypto.WotsSignSource

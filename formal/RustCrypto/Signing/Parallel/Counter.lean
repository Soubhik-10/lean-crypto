module
public import RustCrypto.Wots.Encoding.CounterSearch
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelCounter
open RustCrypto.CounterSearch
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- Search keeps the full ordinal, even where the encoding narrows it to a 32-bit word. -/
def search (headBytes : List U8) (message : Node) : Nat → Nat → Option (Nat × Digits)
  | _, 0 => none
  | start, fuel+1 =>
      match accept headBytes message (counterWord start) with
      | some digits => some (start,digits)
      | none => search headBytes message (start+1) fuel

def ordinalResult (result : Option (U64 × Digits)) : Option (Nat × Digits) :=
  result.map (fun entry => (entry.1.val,entry.2))

theorem search_zero (headBytes : List U8) (message : Node) (start : Nat) :
    search headBytes message start 0 = none := rfl

theorem search_succ (headBytes : List U8) (message : Node) (start fuel : Nat) :
    search headBytes message start (fuel+1) =
      match accept headBytes message (counterWord start) with
      | some digits => some (start,digits)
      | none => search headBytes message (start+1) fuel := rfl

/-- Forgetting the full ordinal gives exactly the scalar source search's counter word and digits. -/
theorem search_scalar (headBytes : List U8) (message : Node) (start fuel : Nat) :
    (search headBytes message start fuel).map (fun entry => (counterWord entry.1,entry.2)) =
      CounterSearch.search headBytes message start fuel := by
  induction fuel generalizing start with
  | zero => rfl
  | succ fuel ih =>
    rw [search_succ,CounterSearch.search_succ]
    cases accept headBytes message (counterWord start) with
    | some digits => rfl
    | none => exact ih (start+1)

/-- Adjacent complete windows preserve earliest success and exact exhaustion. -/
theorem search_append (headBytes : List U8) (message : Node) (start left right : Nat) :
    search headBytes message start (left+right) =
      (search headBytes message start left).orElse
        (fun _ => search headBytes message (start+left) right) := by
  induction left generalizing start with
  | zero => simp [search]
  | succ left ih =>
    rw [show left+1+right = (left+right)+1 by omega,search_succ,search_succ]
    cases accept headBytes message (counterWord start) with
    | some digits => rfl
    | none => simpa only [Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using ih (start+1)

@[step] theorem body_spec (address : Address) (message : Node) (limit counter : U64)
    (hrun : counter.val < limit.val) :
    lean_sphincs.signing_tasks.find_encoding_range_loop.body message limit address counter ⦃ result =>
      match result with
      | .cont (nextAddress,nextCounter) =>
          accept (address.val.take 48) message (counterWord counter.val) = none ∧
          nextAddress.val.take 48 = address.val.take 48 ∧ nextCounter.val = counter.val+1
      | .done (out,nextAddress) =>
          ∃ digits, accept (address.val.take 48) message (counterWord counter.val) = some digits ∧
            out = some (counter,digits) ∧ nextAddress.val.take 48 = address.val.take 48 ⦄ := by
  unfold lean_sphincs.signing_tasks.find_encoding_range_loop.body
  have hbranch : counter < limit := by scalar_tac
  simp only [ite_eq_left hbranch]
  step with counter_cast_spec
  step
  have ha : a = core.num.U32.to_be_bytes i := by
    apply Aeneas.Std.Array.ext
    simpa [core.num.U32.to_be_bytes] using a_post
  subst a
  step with encode_node_spec
  step with Codeword.codeword_spec
  have hopt : o = accept (address.val.take 48) message (counterWord counter.val) := by
    simpa only [accept,fb_post,i_post] using o_post
  rw [hopt]
  cases htrial : accept (address.val.take 48) message (counterWord counter.val) with
  | none =>
    step
    exact ⟨fb_post1,by assumption⟩
  | some digits =>
    simp only [WP.spec_ok]
    exact ⟨digits,rfl,rfl,fb_post1⟩

/-- The actual range worker returns the least accepted ordinal in its complete half-open interval. -/
@[step] theorem range_loop_spec (address : Address) (message : Node) (limit counter : U64) :
    lean_sphincs.signing_tasks.find_encoding_range_loop address message limit counter ⦃ out =>
      ordinalResult out.1 = search (address.val.take 48) message counter.val (limit.val-counter.val) ∧
      out.2.val.take 48 = address.val.take 48 ⦄ := by
  let headBytes := address.val.take 48
  let expected := search headBytes message counter.val (limit.val-counter.val)
  unfold lean_sphincs.signing_tasks.find_encoding_range_loop
  apply loop.spec_decr_nat
    (fun state : Address × U64 => limit.val-state.2.val)
    (fun state : Address × U64 => state.1.val.take 48 = headBytes ∧
      expected = search headBytes message state.2.val (limit.val-state.2.val))
  · rintro ⟨currentAddress,currentCounter⟩ ⟨hprefix,hmodel⟩
    dsimp only at hprefix hmodel
    dsimp only
    by_cases hrun : currentCounter.val < limit.val
    · apply WP.spec_mono (body_spec currentAddress message limit currentCounter hrun)
      intro result hresult
      have hf : limit.val-currentCounter.val = (limit.val-(currentCounter.val+1))+1 := by omega
      cases result with
      | cont state =>
        rcases state with ⟨nextAddress,nextCounter⟩
        rcases hresult with ⟨hnone,hhead,hnext⟩
        have hn : accept headBytes message (counterWord currentCounter.val) = none := by
          simpa only [hprefix] using hnone
        refine ⟨⟨hhead.trans hprefix,?_⟩,by scalar_tac⟩
        rw [hmodel,hf,search_succ,hn,hnext]
      | done value =>
        rcases value with ⟨out,nextAddress⟩
        rcases hresult with ⟨digits,haccepted,hout,hhead⟩
        have ha : accept headBytes message (counterWord currentCounter.val) = some digits := by
          simpa only [hprefix] using haccepted
        refine ⟨?_,hhead.trans hprefix⟩
        change ordinalResult out = expected
        rw [hout,hmodel,hf,search_succ,ha]
        rfl
    · have hstop : ¬currentCounter < limit := by scalar_tac
      have hz : limit.val-currentCounter.val = 0 := by omega
      simp only [lean_sphincs.signing_tasks.find_encoding_range_loop.body,ite_eq_right hstop,WP.spec_ok]
      refine ⟨?_,hprefix⟩
      change none = expected
      simpa only [hz,search_zero] using hmodel.symm
  · exact ⟨rfl,rfl⟩

@[step] theorem find_encoding_range_spec (address : Address) (message : Node) (start limit : U64) :
    lean_sphincs.signing_tasks.find_encoding_range address message start limit ⦃ out =>
      ordinalResult out.1 = search (address.val.take 48) message start.val (limit.val-start.val) ∧
      out.2.val.take 48 = address.val.take 48 ⦄ := by
  unfold lean_sphincs.signing_tasks.find_encoding_range
  exact range_loop_spec address message limit start

@[step] theorem find_encoding_range_scalar_spec (address : Address) (message : Node) (start limit : U64) :
    lean_sphincs.signing_tasks.find_encoding_range address message start limit ⦃ out =>
      out.1.map (fun entry => (counterWord entry.1.val,entry.2)) =
        CounterSearch.search (address.val.take 48) message start.val (limit.val-start.val) ∧
      out.2.val.take 48 = address.val.take 48 ⦄ := by
  apply WP.spec_mono (find_encoding_range_spec address message start limit)
  intro out hout
  constructor
  · have h := congrArg (Option.map (fun entry => (counterWord entry.1,entry.2))) hout.1
    simpa only [ordinalResult,Option.map_map,Function.comp_def,search_scalar] using h
  · exact hout.2

end RustCrypto.ParallelCounter

module
public import RustCrypto.Wots.Chain
public import RustCrypto.Hash.Secrets
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain
open Implementation.Shake256 (Reader)
set_option maxHeartbeats 2000000

def domain (address : Address) (tag pair : U32) : Address :=
  Aeneas.Std.Array.from (((address.val.set 27 (UScalar.cast .U8 tag)).setSlice!
    28 (core.num.U32.to_be_bytes pair).val).setSlice! 32 (List.replicate 8 0#u8)) (by simp)

@[step] theorem domain_spec (address : Address) (tag pair : U32) :
    lean_sphincs.hash.HashContext.set_domain address tag pair ⦃ out =>
      out = domain address tag pair ⦄ := by
  apply WP.spec_mono (RustCrypto.set_domain_spec address tag pair)
  intro out hout
  apply Aeneas.Std.Array.ext
  simpa only [domain, Aeneas.Std.Array.from_val] using hout

def prfAddress (address : Address) (pair : U32) : Address :=
  positioned (domain address 5#u32 pair) 0#u32 0#u32

def chainReader (address : Address) (seed : Aeneas.Std.Array U8 32#usize) (pair : U32) : Reader :=
  Implementation.Shake256.finalize (((prfAddress address pair).val.take 40 ++ seed.val).map
    fun b => UInt8.ofBitVec b.bv)

@[step] theorem chain_secrets_spec (address : Address) (seed : Aeneas.Std.Array U8 32#usize) (pair : U32) :
    lean_sphincs.wots.chain_secrets address seed pair ⦃ r next =>
      r = chainReader address seed pair ∧ next = domain (prfAddress address pair) 0#u32 pair ⦄ := by
  unfold lean_sphincs.wots.chain_secrets
  simp only [lean_sphincs.wots.WOTS_PRF, lean_sphincs.wots.WOTS_CHAIN]
  step with domain_spec
  step with RustCrypto.set_position_spec
  step with RustCrypto.hash_context_secrets_spec
  step with domain_spec
  have ha : address2 = prfAddress address pair := by
    apply Aeneas.Std.Array.ext
    simpa only [prfAddress, positioned, Aeneas.Std.Array.from_val, address1_post] using address2_post
  simp_all [chainReader]

def streamNode (r : Reader) : Node :=
  let bytes := (Implementation.Shake256.read LeanVM.Semantics.keccakF1600 r 18).1
  Aeneas.Std.Array.from (bytes.map fun b => (⟨b.toBitVec⟩ : U8))
    (by simp [bytes, Implementation.Shake256.read_length])

def publicStep (address : Address) (reader : Reader) (chain : Nat) : Node × Address :=
  walk 3 0 (stepWord chain) address (streamNode reader)

@[step] theorem public_body_spec (address : Address) (ends : List U8) (reader : Reader)
    (chain : Usize) (hrun : chain.val < 72) :
    lean_sphincs.wots.public_leaf_loop.body address ends reader chain ⦃ out =>
      match out with
      | .cont (nextAddress, nextEnds, nextReader, nextChain) =>
        nextChain.val = chain.val + 1 ∧ nextAddress = (publicStep address reader chain.val).2 ∧
        nextEnds = ends ++ (publicStep address reader chain.val).1.val ∧
        nextReader = {reader with offset := reader.offset + 18}
      | .done _ => False ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop.body
  simp only [lean_sphincs.params.WOTS_CHAINS, lean_sphincs.params.CHAIN_END]
  have hbranch : chain < 72#usize := by scalar_tac
  simp only [ite_eq_left hbranch, alloy_primitives.bits.fixed.FixedBytes.new,
    alloy_primitives.utils.Keccak256.update,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
  step*
  have hi : i = stepWord chain.val := by
    apply UScalar.eq_of_val_eq
    simp only [i_post, UScalar.cast_val_eq, stepWord]
    rfl
  have ha : a = streamNode reader := by
    apply Aeneas.Std.Array.ext
    simpa only [streamNode, Aeneas.Std.Array.from_val] using a_post
  have hw : (node1, address1) = publicStep address reader chain.val := by
    simpa only [hi, ha, publicStep, Nat.sub_zero] using node1_post
  rw [← hw]
  simp_all only [Aeneas.Std.Array.to_slice, Slice.from_val]
  simp [Implementation.Shake256.read]

@[irreducible] def publicCollect : Nat → Nat → Address → List U8 → Reader → Address × List U8
  | 0, _, address, ends, _ => (address, ends)
  | fuel+1, chain, address, ends, reader =>
    let next := publicStep address reader chain
    publicCollect fuel (chain+1) next.2 (ends ++ next.1.val) {reader with offset := reader.offset + 18}

@[step] theorem public_loop_spec (address : Address) (ends : List U8) (reader : Reader) (chain : Usize) :
    lean_sphincs.wots.public_leaf_loop address ends reader chain ⦃ out =>
      out = publicCollect (72 - chain.val) chain.val address ends reader ⦄ := by
  let expected := publicCollect (72 - chain.val) chain.val address ends reader
  unfold lean_sphincs.wots.public_leaf_loop
  apply loop.spec_decr_nat
    (fun state : Address × List U8 × Reader × Usize => 72-state.2.2.2.val)
    (fun state : Address × List U8 × Reader × Usize =>
      expected = publicCollect (72-state.2.2.2.val) state.2.2.2.val state.1 state.2.1 state.2.2.1)
  · rintro ⟨currentAddress, currentEnds, currentReader, currentChain⟩ hmodel
    dsimp only at hmodel ⊢
    by_cases hrun : currentChain.val < 72
    · apply WP.spec_mono (public_body_spec currentAddress currentEnds currentReader currentChain hrun)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress, nextEnds, nextReader, nextChain⟩
        rcases hresult with ⟨hc, ha, he, hr⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hmodel]
        have hf : 72-currentChain.val = (72-(currentChain.val+1))+1 := by omega
        rw [hf, publicCollect]
        simp only [hc, ha, he, hr]
    · have hstop : ¬ currentChain < lean_sphincs.params.WOTS_CHAINS := by
        simp only [lean_sphincs.params.WOTS_CHAINS]
        scalar_tac
      have hz : 72-currentChain.val = 0 := by omega
      simp only [lean_sphincs.wots.public_leaf_loop.body, ite_eq_right hstop, WP.spec_ok]
      simpa only [hz, publicCollect] using hmodel.symm
  · rfl

@[irreducible] def publicLeaf (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (pair : U32) : Node × Address :=
  let pk := domain address 1#u32 pair
  let ends := publicCollect 72 0 (domain (prfAddress pk pair) 0#u32 pair)
    (pk.val.take 40) (chainReader pk seed pair)
  (Aeneas.Std.Array.from ((digest ends.2).val.take 18) (by simp), ends.1)

/-- The translated WOTS public leaf reads and hashes all 72 chain ends in order. -/
@[step] theorem public_leaf_spec (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (pair : U32) : lean_sphincs.wots.public_leaf address seed pair ⦃ out =>
      out = publicLeaf address seed pair ⦄ := by
  unfold lean_sphincs.wots.public_leaf
  simp only [lean_sphincs.wots.WOTS_PUBLIC_KEY, alloy_primitives.utils.Keccak256.finalize]
  step with domain_spec
  step with RustCrypto.accumulator_spec
  step with chain_secrets_spec
  step with public_loop_spec
  step with RustCrypto.truncate_spec
  apply Prod.ext
  · apply Aeneas.Std.Array.ext
    simp_all [publicLeaf]
    rw [← address3_post]
  · simp_all [publicLeaf]
    rw [← address3_post]

end RustCrypto.WotsSource

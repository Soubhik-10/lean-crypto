module
public import RustCrypto.Wots.Prf
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain
open Implementation.Shake256 (Reader)
set_option maxHeartbeats 2000000

def publicStep (address : Address) (reader : Reader) (chain : Nat) : Node × Address :=
  walk 15 0 (stepWord chain) address (streamNode reader)

@[step] theorem public_body_spec (address : Address) (ends : List U8) (reader : Reader)
    (chain : Usize) (hrun : chain.val < 36) :
    lean_sphincs.wots.public_leaf_loop.body address ends reader chain ⦃ out =>
      match out with
      | .cont (nextAddress, nextEnds, nextReader, nextChain) =>
        nextChain.val = chain.val + 1 ∧ nextAddress = (publicStep address reader chain.val).2 ∧
        nextEnds = ends ++ (publicStep address reader chain.val).1.val ∧
        nextReader = {reader with offset := reader.offset + 18}
      | .done _ => False ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop.body
  simp only [lean_sphincs.params.WOTS_CHAINS, lean_sphincs.params.CHAIN_END]
  have hbranch : chain < 36#usize := by scalar_tac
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
  simp [Implementation.Shake256.read_cursor]

@[irreducible] def publicCollect : Nat → Nat → Address → List U8 → Reader → Address × List U8
  | 0, _, address, ends, _ => (address, ends)
  | fuel+1, chain, address, ends, reader =>
    let next := publicStep address reader chain
    publicCollect fuel (chain+1) next.2 (ends ++ next.1.val) {reader with offset := reader.offset + 18}

@[step] theorem public_loop_spec (address : Address) (ends : List U8) (reader : Reader) (chain : Usize) :
    lean_sphincs.wots.public_leaf_loop address ends reader chain ⦃ out =>
      out = publicCollect (36 - chain.val) chain.val address ends reader ⦄ := by
  let expected := publicCollect (36 - chain.val) chain.val address ends reader
  unfold lean_sphincs.wots.public_leaf_loop
  apply loop.spec_decr_nat
    (fun state : Address × List U8 × Reader × Usize => 36-state.2.2.2.val)
    (fun state : Address × List U8 × Reader × Usize =>
      expected = publicCollect (36-state.2.2.2.val) state.2.2.2.val state.1 state.2.1 state.2.2.1)
  · rintro ⟨currentAddress, currentEnds, currentReader, currentChain⟩ hmodel
    dsimp only at hmodel ⊢
    by_cases hrun : currentChain.val < 36
    · apply WP.spec_mono (public_body_spec currentAddress currentEnds currentReader currentChain hrun)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextAddress, nextEnds, nextReader, nextChain⟩
        rcases hresult with ⟨hc, ha, he, hr⟩
        refine ⟨?_, by scalar_tac⟩
        rw [hmodel]
        have hf : 36-currentChain.val = (36-(currentChain.val+1))+1 := by omega
        rw [hf, publicCollect]
        simp only [hc, ha, he, hr]
    · have hstop : ¬ currentChain < lean_sphincs.params.WOTS_CHAINS := by
        simp only [lean_sphincs.params.WOTS_CHAINS]
        scalar_tac
      have hz : 36-currentChain.val = 0 := by omega
      simp only [lean_sphincs.wots.public_leaf_loop.body, ite_eq_right hstop, WP.spec_ok]
      simpa only [hz, publicCollect] using hmodel.symm
  · rfl

@[irreducible] def publicLeaf (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (pair : U32) : Node × Address :=
  let pk := domain address 1#u32 pair
  let ends := publicCollect 36 0 (domain (prfAddress pk pair) 0#u32 pair)
    (pk.val.take 40) (chainReader pk seed pair)
  (Aeneas.Std.Array.from ((digest ends.2).val.take 18) (by simp), ends.1)

/-- The translated WOTS public leaf reads and hashes all 36 chain ends in order. -/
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

namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

private theorem collect_statement (layer tree leaf : Nat) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (initial : Address) (hframe : initial.val.take 27 = treePrefix seed layer tree) (fuel : Nat) :
    ∀ (start : Nat) (address : Address) (ends : List U8), start+fuel ≤ 36 →
      address.val.take 32 = chainHead seed layer tree leaf →
      let r := WotsSource.chainReader initial secret (stepWord leaf)
      let out := WotsSource.publicCollect fuel start address ends {r with offset := 18*start}
      out.2.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endBytes (leafEnd (nativeNode seed) (native secret).toList layer tree leaf) start fuel ∧
        out.1.val.take 32 = address.val.take 32 := by
  induction fuel with
  | zero =>
    intro start address ends _ _
    simp [WotsSource.publicCollect,endBytes]
  | succ n ih =>
    intro start address ends hbound hhead
    have hi : start < 36 := by omega
    let i : Fin 36 := ⟨start,hi⟩
    let reader := WotsSource.chainReader initial secret (stepWord leaf)
    let cur := {reader with offset := 18*start}
    let next := WotsSource.publicStep address cur start
    have hsecret := WotsSource.streamNode_otsSecrets layer tree leaf i initial seed secret hframe
    change nativeNode (WotsSource.streamNode cur) = _ at hsecret
    obtain ⟨hw,hsame⟩ := walk_statement seed layer tree leaf start address (WotsSource.streamNode cur) 0 15 hhead
    change nativeNode next.1 = _ at hw
    change next.2.val.take 32 = address.val.take 32 at hsame
    have hn : next.1.val.map (fun b => UInt8.ofBitVec b.bv) =
        leafEnd (nativeNode seed) (native secret).toList layer tree leaf i := by
      rw [hsecret] at hw
      exact hw
    obtain ⟨ht,hf⟩ := ih (start+1) next.2 (ends ++ next.1.val) (by omega) (hsame.trans hhead)
    have htail := endBytes_succ (leafEnd (nativeNode seed) (native secret).toList layer tree leaf) start n hi
    simp only [WotsSource.publicCollect]
    have hoff : 18*start+18 = 18*(start+1) := by omega
    change (WotsSource.publicCollect n (start+1) next.2 (ends ++ next.1.val) {reader with offset := 18*start+18}).2.map _ = _ ∧
      (WotsSource.publicCollect n (start+1) next.2 (ends ++ next.1.val) {reader with offset := 18*start+18}).1.val.take 32 = _
    rw [hoff]
    constructor
    · rw [ht,List.map_append,hn,htail,List.append_assoc]
    · exact hf.trans hsame

/-- The translated public leaf hashes the 36 complete chain ends in key order. -/
theorem public_leaf_statement (layer tree leaf : Nat) (address : Address) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.public_leaf address secret (stepWord leaf) ⦃ out =>
      nativeNode out.1 = Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) (native secret).toList layer tree leaf ∧
      out.2.val.take 27 = address.val.take 27 ⦄ := by
  apply WP.spec_mono (WotsSource.public_leaf_spec address secret (stepWord leaf))
  intro out hout
  rw [hout]
  delta WotsSource.publicLeaf
  let pair := stepWord leaf
  let pk := WotsSource.domain address 1#u32 pair
  let chain := WotsSource.domain (WotsSource.prfAddress pk pair) 0#u32 pair
  have hpk : pk.val.take 40 = typedKeyHead seed layer tree leaf Sphincs.AddressType.wotsPublicKey 0 0 :=
    domain_typed_head address seed layer tree leaf Sphincs.AddressType.wotsPublicKey hframe
  have hp27 : pk.val.take 27 = treePrefix seed layer tree := by
    simpa only [List.take_take,show min 27 40 = 27 by decide,typed_prefix] using congrArg (List.take 27) hpk
  have hchain := chain_setup_head pk seed layer tree leaf hp27
  have ⟨he,hf⟩ := collect_statement layer tree leaf seed secret pk hp27 36 0 chain (pk.val.take 40) (by decide) hchain
  let reader := WotsSource.chainReader pk secret pair
  have hr := reader_zero reader (by simp only [reader,WotsSource.chainReader,Implementation.Shake256.finalize])
  change (WotsSource.publicCollect 36 0 chain (pk.val.take 40) {reader with offset := 18*0}).2.map _ = _ at he
  change (WotsSource.publicCollect 36 0 chain (pk.val.take 40) {reader with offset := 18*0}).1.val.take 32 = _ at hf
  rw [hr] at he hf
  let result := WotsSource.publicCollect 36 0 chain (pk.val.take 40) reader
  constructor
  · rw [nativeNode,native_list,Aeneas.Std.Array.from_val]
    apply finish_leaf seed secret layer tree leaf result.2
    change result.2.map _ = _ at he
    rw [he,hpk,key_head_native,endBytes,List.drop_zero,
      List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn (leafEnd (nativeNode seed)
        (native secret).toList layer tree leaf)).length ≤ 36)]
  · change result.1.val.take 27 = _
    have hp := congrArg (List.take 27) (hf.trans hchain)
    simpa only [chainHead,List.take_take,show min 27 32 = 27 by decide,typed_prefix,hframe] using hp

end RustCrypto.WotsEthlib

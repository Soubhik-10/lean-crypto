module
public import RustCrypto.Signing.Full.Success
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSignFrom)
set_option maxRecDepth 4096

private def below (stage : Nat) := if stage < 3 then 8*stage else 26

private theorem next_index (l : Sphincs.Layer) (idx : Sphincs.Index) :
    (Sphincs.treeOfIndex l idx).val = idx.val / 2^(below (l.val+1)) := by
  obtain ⟨n,hn⟩ := l
  change n < 3 at hn
  interval_cases n <;> rfl

private theorem stage_list (l : Sphincs.Layer) : stages.drop l.val = l :: stages.drop (l.val+1) := by
  obtain ⟨n,hn⟩ := l
  change n < 3 at hn
  interval_cases n <;> rfl

private def invariant (key : ExpandedKey) (idx : Sphincs.Index) (seed : Node) (limit : Nat)
    (expected : Except Nat (List UInt8)) : State → Prop
  | (a,sourceIndex,buffer,msg,off,stage) =>
    stage.val ≤ 3 ∧ off.val = stageOffset stage.val ∧ sourceIndex.val = idx.val / 2^(below stage.val) ∧
    a.val.take 18 = seed.val ∧
    runStages key idx limit (stages.drop stage.val) (nativeNode msg) ((native buffer).toList.take off.val) = expected

theorem loop_spec (key : ExpandedKey) (idx : Sphincs.Index) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (cache : lean_sphincs.tree.TopTree) (address : Address) (sourceIndex : U64)
    (serialized : Aeneas.Std.Array U8 9930#usize) (node : Node) (hi : sourceIndex.val = idx.val)
    (hpk : nativeNode seed = key.publicSeed) (hsk : nativeBytes secret.val = key.secretSeed.bytes.toList)
    (hf : address.val.take 18 = seed.val) (htop : cachePaths key idx cache) :
    lean_sphincs.signing.sign_with_limit_loop secret limit address cache sourceIndex serialized node 5562#usize 0#usize ⦃ res =>
      nativeResult res = runStages key idx limit.val stages (nativeNode node) ((native serialized).toList.take 5562) ⦄ := by
  let expected := runStages key idx limit.val stages (nativeNode node) ((native serialized).toList.take 5562)
  unfold lean_sphincs.signing.sign_with_limit_loop
  apply loop.spec_decr_nat (fun s : State => 3-s.2.2.2.2.2.val) (invariant key idx seed limit.val expected)
  · rintro ⟨a,i,buf,msg,off,stage⟩ ⟨count,ho,hindex,hframe,hmodel⟩
    dsimp only at count ho hindex hframe hmodel ⊢
    by_cases hrun : stage.val < 3
    · let l : Sphincs.Layer := ⟨stage.val,hrun⟩
      have hl : stage.val = l.val := rfl
      have hin : i.val = idx.val / 2^Sphincs.bitsBelowLayer l := by simpa only [below,ite_eq_left hrun,Sphincs.bitsBelowLayer,l] using hindex
      apply WP.spec_mono (stage_spec key idx l limit cache a i buf msg seed secret off stage hl ho hframe hin hpk hsk htop)
      intro result hr
      rw [hl,stage_list,runStages] at hmodel
      cases hc : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx)
          (Sphincs.leafOfIndex l idx) (nativeNode msg) limit.val 0 with
      | none =>
        rw [hc] at hmodel hr
        cases result with
        | cont s => exact False.elim hr
        | done v => exact hr.2.trans hmodel
      | some pair =>
        obtain ⟨c,values⟩ := pair
        rw [hc] at hmodel hr
        cases result with
        | done v => cases hr.1
        | cont s =>
          rcases s with ⟨a',i',buf',msg',off',stage'⟩
          rcases hr with ⟨hf',hi',hb',hm',ho',hs'⟩
          dsimp only at hf' hi' hb' hm' ho' hs' ⊢
          refine ⟨?_,by omega⟩
          refine ⟨by omega,by rw [ho',hs'],by rw [hi',hs',next_index],hf',?_⟩
          rw [hs',ho',hb']
          by_cases ht : l = Sphincs.topLayer
          · have hlast : stages.drop (l.val+1) = [] := by rw [ht]; rfl
            simp only [hlast,runStages] at hmodel ⊢
            exact hmodel
          · rw [hm' ht]
            exact hmodel
    · have hc : stage.val = 3 := by omega
      unfold lean_sphincs.signing.sign_with_limit_loop.body
      simp only [lift, bind_ok]
      have hstop : ¬stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
        simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq]
        scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok,nativeResult]
      have hoff : off.val = 9930 := by rw [ho,hc]; rfl
      rw [hc,hoff, show stages.drop 3 = [] by rfl,runStages, List.take_of_length_le (show (native buf).toList.length ≤ 9930 by simp [native])] at hmodel
      exact hmodel
  · refine ⟨by scalar_tac,rfl,?_,hf,rfl⟩
    change sourceIndex.val = idx.val / 1
    simpa only [Nat.div_one] using hi

end RustCrypto.FullSign

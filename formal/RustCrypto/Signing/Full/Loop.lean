module
public import RustCrypto.Signing.Full.Success
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

private def below (i : Nat) := (Sphincs.layerHeights.take i).sum

private theorem next_index (l : Fin 3) (idx : Nat) :
    (Sphincs.position idx l.val).1 = idx / 2^(below (l.val+1)) := by
  rcases l with ⟨n,hn⟩
  interval_cases n <;> simp [Sphincs.position,Sphincs.layerHeights,below,Nat.div_div_eq_div_mul]

private theorem stage_list (l : Fin 3) : (List.range 3).drop l.val = l.val :: (List.range 3).drop (l.val+1) := by
  rcases l with ⟨n,hn⟩
  interval_cases n <;> rfl

private def invariant (key : Sphincs.SigningKey) (idx : Nat) (seed : Node) (limit : Nat)
    (expected : Except Failure Sphincs.Bytes) : State → Prop
  | (a,i,buf,msg,off,stage) => stage.val ≤ 3 ∧ off.val = stageOffset stage.val ∧
    i.val = idx / 2^(below stage.val) ∧ a.val.take 18 = seed.val ∧
    runStages key idx limit ((List.range 3).drop stage.val) (nativeNode msg) ((native buf).toList.take off.val) = expected

theorem loop_spec (key : Sphincs.SigningKey) (idx : Nat) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (cache : lean_sphincs.tree.TopTree) (address : Address) (sourceIndex : U64)
    (serialized : Aeneas.Std.Array U8 5646#usize) (node : Node) (hi : sourceIndex.val = idx)
    (hpk : nativeNode seed = key.publicSeed) (hsk : nativeBytes secret.val = key.seed)
    (hf : address.val.take 18 = seed.val) (htop : cachePaths key idx cache) :
    lean_sphincs.signing.sign_with_limit_loop secret limit address cache sourceIndex serialized node 3186#usize 0#usize ⦃ res =>
      nativeResult res = runStages key idx limit.val [0,1,2] (nativeNode node) ((native serialized).toList.take 3186) ⦄ := by
  let expected := runStages key idx limit.val [0,1,2] (nativeNode node) ((native serialized).toList.take 3186)
  unfold lean_sphincs.signing.sign_with_limit_loop
  apply loop.spec_decr_nat (fun s : State => 3-s.2.2.2.2.2.val) (invariant key idx seed limit.val expected)
  · rintro ⟨a,i,buf,msg,off,stage⟩ ⟨count,ho,hindex,hframe,hmodel⟩
    dsimp only at count ho hindex hframe hmodel ⊢
    by_cases hrun : stage.val < 3
    · let l : Fin 3 := ⟨stage.val,hrun⟩
      have hl : stage.val = l.val := rfl
      apply WP.spec_mono (stage_spec key idx l limit cache a i buf msg seed secret off stage hl ho hframe hindex hpk hsk htop)
      intro result hr
      rw [hl,stage_list,runStages,layer_choice] at hmodel
      cases hc : choice key idx l (nativeNode msg) limit.val with
      | none =>
        rw [hc] at hmodel hr
        cases result with
        | cont => exact False.elim hr
        | done => exact hr.2.trans hmodel
      | some sig =>
        rw [hc] at hmodel hr
        cases result with
        | done => cases hr.1
        | cont state =>
          rcases state with ⟨a',i',buf',msg',off',stage'⟩
          rcases hr with ⟨hf',hi',hb',hm',ho',hs'⟩
          dsimp only at hf' hi' hb' hm' ho' hs' ⊢
          refine ⟨?_,by omega⟩
          refine ⟨by omega,by rw [ho',hs'],by rw [hi',hs',next_index],hf',?_⟩
          rw [hs',ho',hb']
          by_cases ht : l.val = 2
          · have hlast : (List.range 3).drop (l.val+1) = [] := by rw [ht]; rfl
            simpa only [Option.map_some,hlast,runStages] using hmodel
          · rw [hm' ht]
            simpa only [Option.map_some,ite_eq_right ht] using hmodel
    · have hc : stage.val = 3 := by omega
      unfold lean_sphincs.signing.sign_with_limit_loop.body
      simp only [lift,bind_ok]
      have hstop : ¬stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
        simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq]
        scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok,nativeResult]
      have hoff : off.val = 5646 := by rw [ho,hc]; rfl
      rw [hc,hoff] at hmodel
      change Except.ok (native buf).toList = expected
      simpa only [show (List.range 3).drop 3 = [] by rfl,runStages,List.take_of_length_le (show (native buf).toList.length ≤ 5646 by simp)] using hmodel
  · exact ⟨by decide +revert,rfl,by simpa [below] using hi,hf,rfl⟩

end RustCrypto.FullSign

module
public import RustCrypto.Wots.Signing.Bridge
public import RustCrypto.Wots.Encoding.SearchBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

private theorem encoded_digit (digits : WotsSignSource.Digits) (code : List Nat)
    (h : digitValues digits = code) (i : Fin 36) : digits[i.val]!.val = code.getD i.val 0 := by
  subst code
  have hi : i.val < digits.val.length := by simp
  rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos digits.val i.val hi,digitValues,
    ← List.getElem_eq_getD (h := by simp) 0,List.getElem_map]

private theorem collect_length (digits : WotsSignSource.Digits) (fuel : Nat) (chain : Nat) (a : Address)
    (output : List U8) (reader : Implementation.Shake256.Reader) :
    (WotsSignSource.signCollect digits fuel chain a output reader).2.length = output.length := by
  induction fuel generalizing chain a output reader with
  | zero => rw [WotsSignSource.signCollect]
  | succ fuel ih =>
    rw [WotsSignSource.signCollect,ih,List.length_setSlice!]

theorem sign_output_length (address : Address) (secret : Aeneas.Std.Array U8 32#usize) (pair : U32)
    (message : Node) (output : Slice U8) (limit : U64) (hout : 652 ≤ output.val.length) :
    lean_sphincs.wots.sign address secret pair message output limit ⦃ out =>
      out.2.2.val.length = output.val.length ⦄ := by
  apply WP.spec_mono (WotsSignSource.sign_spec address secret pair message output limit hout)
  intro out h
  dsimp only at h
  split at h
  · rw [h.2.1]
  · obtain ⟨_,_,_,hm⟩ := h
    have hl := congrArg (fun p : Address × List U8 => p.2.length) hm
    simpa only [collect_length,List.length_setSlice!] using hl

/-- The compiled signer returns the release's bounded result and writes precisely its 652 bytes. -/
@[step] theorem sign_statement (layer tree leaf : Nat) (address : Address) (seed message : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (output : Slice U8) (limit : U64)
    (hframe : address.val.take 27 = treePrefix seed layer tree) (hsize : 652 ≤ output.val.length) :
    lean_sphincs.wots.sign address secret (stepWord leaf) message output limit ⦃ out =>
      out.2.1.val.take 27 = address.val.take 27 ∧
      match Implementation.wotsSignWithLimit LeanVM.Semantics.keccakF1600 (nativeNode seed) (native secret).toList
        layer tree leaf (nativeNode message) limit.val with
      | none => out.1 = none ∧ out.2.2 = output
      | some signature => out.1 = some () ∧ out.2.2.val.map (fun b => UInt8.ofBitVec b.bv) =
          signature ++ (output.val.map (fun b => UInt8.ofBitVec b.bv)).drop 652 ⦄ := by
  let pair := stepWord leaf
  let initial := WotsSource.domain address 7#u32 pair
  have hi : initial.val.take 40 = typedKeyHead seed layer tree leaf Sphincs.AddressType.encoding 0 0 :=
    domain_typed_head address seed layer tree leaf Sphincs.AddressType.encoding hframe
  have hinit : initial.val.take 27 = treePrefix seed layer tree := by
    simpa only [List.take_take,show min 27 40 = 27 by decide,typed_prefix] using congrArg (List.take 27) hi
  have hp : (initial.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      nativeNode seed ++ Sphincs.address layer tree Sphincs.AddressType.encoding leaf := by
    rw [hi,key_head_native]
  have hs := search_statement (initial.val.take 40) message (nativeNode seed) layer tree leaf hp limit.val 0
  apply WP.spec_mono (WotsSignSource.sign_spec address secret pair message output limit hsize)
  intro out ho
  dsimp only at ho
  unfold Implementation.wotsSignWithLimit
  cases hsrc : CounterSearch.search (initial.val.take 40) message 0 limit.val with
  | none =>
    rw [hsrc] at hs ho
    cases href : Sphincs.wotsCounter (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
      layer tree leaf (nativeNode message) limit.val 0 with
    | none =>
      have h27 := congrArg (List.take 27) ho.2.2
      simp only [List.take_take,show min 27 40 = 27 by decide] at h27
      exact ⟨h27.trans (hinit.trans hframe.symm),ho.1,ho.2.1⟩
    | some val => rw [href] at hs; contradiction
  | some sv =>
    obtain ⟨counter,digits⟩ := sv
    rw [hsrc] at hs ho
    cases href : Sphincs.wotsCounter (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
      layer tree leaf (nativeNode message) limit.val 0 with
    | none => rw [href] at hs; contradiction
    | some val =>
      obtain ⟨c,code⟩ := val
      rw [href] at hs
      simp only [Option.map_some,Option.some.injEq,Prod.mk.injEq] at hs
      obtain ⟨hok,searched,hpre,hout⟩ := ho
      have hf : searched.val.take 27 = treePrefix seed layer tree := by
        have hp := congrArg (List.take 27) hpre
        simp only [List.take_take,show min 27 40 = 27 by decide] at hp
        exact hp.trans hinit
      let chain := WotsSource.domain (WotsSource.prfAddress searched pair) 0#u32 pair
      let reader := WotsSource.chainReader searched secret pair
      let buf := output.val.setSlice! 0 (core.num.U32.to_be_bytes counter).val
      let stop := fun i => code.getD i 0
      have hchain := chain_setup_head searched seed layer tree leaf hf
      have ⟨hb,hn⟩ := sign_collect_statement layer tree leaf seed secret searched digits stop hf
        (encoded_digit digits code hs.2) 36 0 chain buf (by decide) (by simpa [buf] using hsize) hchain
      have hr := reader_zero reader (by simp only [reader,WotsSource.chainReader,Implementation.Shake256.finalize])
      change (WotsSignSource.signCollect digits 36 0 chain buf {reader with offset := 18*0}).2.map _ = _ at hb
      change (WotsSignSource.signCollect digits 36 0 chain buf {reader with offset := 18*0}).1.val.take 32 = _ at hn
      rw [hr] at hb hn
      have ha := congrArg (fun p : Address × List U8 => p.1.val.take 27) hout
      have h27 := congrArg (List.take 27) (hn.trans hchain)
      constructor
      · rw [ha]
        simpa only [chainHead,List.take_take,show min 27 32 = 27 by decide,typed_prefix, hframe] using h27
      · refine ⟨hok,?_⟩
        have hm := congrArg (fun p : Address × List U8 => p.2.map (fun b => UInt8.ofBitVec b.bv)) hout
        rw [hm,hb]
        have hbe := be32 counter
        rw [native_list] at hbe
        have hc : counter.val = c % 256^4 := by change counter.bv.toNat = _; rw [hs.1]; rfl
        rw [hc,bigEndian_mod c 4 4 (by decide)] at hbe
        simp only [endBytes,List.drop_zero,List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn
          (signedNode (nativeNode seed) (native secret).toList layer tree leaf stop)).length ≤ 36),
          buf,List.map_setSlice!,hbe]
        rw [key_values (nativeNode seed) (native secret).toList layer tree leaf stop]
        have hfour : min 4 output.val.length = 4 := Nat.min_eq_left (by omega)
        simp [List.setSlice!,Sphincs.bigEndian,List.take_of_length_le,hfour,stop,List.append_assoc,List.drop_append,List.drop_drop,
          -List.ofFn_succ]
        rfl

end RustCrypto.WotsEthlib

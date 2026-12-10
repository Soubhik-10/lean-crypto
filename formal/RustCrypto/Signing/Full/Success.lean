module
public import RustCrypto.Signing.Full.Failure
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSignFrom)
set_option maxRecDepth 4096

/-- A production signing iteration fills one WOTS section and its XMSS path, or reports the exhausted layer. -/
theorem stage_spec (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer) (limit : U64)
    (cache : lean_sphincs.tree.TopTree) (address : Address) (sourceIndex : U64)
    (serialized : Aeneas.Std.Array U8 9930#usize) (node seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (off stage : Usize) (hstage : stage.val = l.val) (hoff : off.val = stageOffset l.val)
    (htag : address.val.take 18 = seed.val) (hindex : sourceIndex.val = idx.val / 2^Sphincs.bitsBelowLayer l)
    (hpk : nativeNode seed = key.publicSeed) (hsk : nativeBytes secret.val = key.secretSeed.bytes.toList)
    (hcache : cachePaths key idx cache) :
    lean_sphincs.signing.sign_with_limit_loop.body secret limit cache address sourceIndex serialized node off stage
      ⦃ out => resultAt key idx l seed ((native serialized).toList.take off.val)
        (otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx) (Sphincs.leafOfIndex l idx)
          (nativeNode node) limit.val 0) out ⦄ := by
  let tree := Sphincs.treeOfIndex l idx
  let leaf := Sphincs.leafOfIndex l idx
  have hs : stage.val < 3 := hstage ▸ l.isLt
  have hcapacity := layer_capacity l
  have hstep := layer_offset l
  have hheight : Sphincs.layerHeight l ≤ 10 := by unfold Sphincs.layerHeight; split <;> decide
  have hrun : stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
    simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq]
    scalar_tac
  unfold lean_sphincs.signing.sign_with_limit_loop.body
  simp only [lift,bind_ok,ite_eq_left hrun]
  step as ⟨height,hheightWord⟩
  have hh : height = stepWord (Sphincs.layerHeight l) := by
    have he : height = lean_sphincs.params.LAYER_HEIGHTS.val[stage.val]! := by
      rw [getElem!_pos _ stage.val (by scalar_tac)]
      exact hheightWord
    rw [he,hstage,height_index]
  rw [hh]
  step with LayerInput.take_layer_typed_spec sourceIndex l idx hindex as ⟨lf,nextIndex,hlf,htree,htreeVal⟩
  rw [hlf]
  have hcast : UScalar.cast .U32 stage = stepWord l.val := by
    apply UScalar.eq_of_val_eq
    have hword : (stepWord l.val).val = l.val := Nat.mod_eq_of_lt (by omega)
    rw [hword]
    scalar_tac
  rw [hcast]
  have haddress := ContextFrame.set_tree_frame_spec address seed l tree htag
  rw [← htree] at haddress
  step with haddress as ⟨layerAddress,hlayer⟩
  simp only [lean_sphincs.params.NODE_BYTES]
  have hcastH : (UScalar.cast .Usize (stepWord (Sphincs.layerHeight l))).val = Sphincs.layerHeight l := by
    rw [UScalar.cast_val_eq,LayerInput.height_word_val]
    exact Nat.mod_eq_of_lt (by have hp := System.Platform.numBits_eq; cases hp <;> scalar_tac)
  step as ⟨pathSize,hpathSize⟩
  have hsz : pathSize.val = 18*Sphincs.layerHeight l := by scalar_tac
  step with wots_size_spec as ⟨wotsSize,hwotsSize⟩
  rw [hwotsSize]
  step as ⟨layerSize,hlayerSize⟩
  have hls : layerSize.val = 1300+18*Sphincs.layerHeight l := by scalar_tac
  step as ⟨endOff,hendOff⟩
  have heo : endOff.val = stageOffset (l.val+1) := by omega
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray,Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨output,restore,houtput,houtputLen,hrestore⟩
  have hol : output.val.length = 1300+18*Sphincs.layerHeight l := by
    dsimp only [Slice.length] at houtputLen
    omega
  step as ⟨wo,restoreWots,hwo,hwl,hwback⟩
  have hwl' : wo.val.length = 1300 := hwl
  step with WotsEthlib.sign_statement key l tree leaf layerAddress seed node secret wo limit hpk hsk hlayer (by omega)
    as ⟨status,signedAddress,filled,hsignedFrame,hsigned⟩
  cases hc : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l tree leaf (nativeNode node) limit.val 0 with
  | none =>
    rw [hc] at hsigned
    rw [hsigned.1]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      resultAt, nativeResult]
    step*
  | some v =>
    obtain ⟨c,values⟩ := v
    rw [hc] at hsigned
    have hd : (nativeBytes wo.val).drop 1300 = [] := List.drop_eq_nil_iff.mpr (by simp [nativeBytes,hwl'])
    have hwbytes : nativeBytes filled.val = HashSig.bigEndianBytes 4 c ++ Sphincs.digestsPayload values := by
      simpa only [hd,List.append_nil] using hsigned.2
    rw [hsigned.1]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok]
    have hfull : (do
      let (finalAddress,finalNode,layerOutput,path) ← selectPath secret cache signedAddress node (restoreWots filled) stage
        (stepWord (Sphincs.layerHeight l)) (stepWord leaf.val)
      let (pathOutput,restorePath) ← core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut { start := 1300#usize } layerOutput
      let writtenPath ← lean_sphincs.signature.write_nodes pathOutput path
      let nextStage ← stage + 1#usize
      ok (show ControlFlow State Signed from .cont
        (finalAddress,nextIndex,restore (restorePath writtenPath),finalNode,endOff,nextStage))) ⦃ out =>
        resultAt key idx l seed ((native serialized).toList.take off.val) (some (c,values)) out ⦄ := by
      have htop : l = Sphincs.topLayer → lean_sphincs.tree.TopTree.path cache (stepWord leaf.val)
          ⦃ p => p.val.map nativeNode = List.ofFn (pathValue key idx l) ⦄ := by
        rintro rfl
        exact hcache
      step with select_path_spec key idx l seed node secret signedAddress (restoreWots filled) cache stage
        hstage (hsignedFrame.trans hlayer) hpk hsk htop
        as ⟨finalAddress,finalNode,layerOutput,path,hfinal,hvalue,hlout,hpath⟩
      have hos : layerOutput.val.length = 1300+18*Sphincs.layerHeight l := by
        rw [hlout,hwback,List.length_setSlice!]
        exact hol
      step as ⟨po,restorePath,hpo,hpol,hpr⟩
      have hplen : po.val.length = 18*Sphincs.layerHeight l := by dsimp only [Slice.length] at hpol; omega
      step with write_path_spec path po key idx l hplen hpath as ⟨writtenPath,hwpath⟩
      step as ⟨nextStage,hnext⟩
      simp only [resultAt, success]
      have hwlen : (HashSig.bigEndianBytes 4 c ++ Sphincs.digestsPayload values).length = 1300 := by
        rw [List.length_append, payload_length]
        simp [HashSig.bigEndianBytes, Sphincs.chainCount]
      have hpathlen : (Sphincs.digestsPayload (pathValue key idx l)).length = 18*Sphincs.layerHeight l := by
        rw [payload_length,Nat.mul_comm]
      let head := HashSig.bigEndianBytes 4 c ++ Sphincs.digestsPayload values
      let suffix := Sphincs.digestsPayload (pathValue key idx l)
      have hwrite : nativeBytes (restorePath writtenPath).val = head ++ suffix := by
        rw [hpr,hlout,hwback]
        simp only [nativeBytes,List.map_setSlice!]
        rw [hwpath]
        change ((nativeBytes output.val).setSlice! 0 (nativeBytes filled.val)).setSlice! 1300 suffix = _
        rw [show nativeBytes filled.val = head from hwbytes]
        have hp : (nativeBytes output.val).length = head.length + suffix.length := by
          simpa only [nativeBytes, List.length_map, head, suffix, hwlen, hpathlen] using hol
        simpa only [head,hwlen] using overwrite_pair (nativeBytes output.val) head suffix hp
      have hencoded : head ++ suffix = (layerSignature key idx l c values).toBytes := by rfl
      refine ⟨ContextFrame.tree_seed finalAddress seed l tree (hfinal.trans (hsignedFrame.trans hlayer)),htreeVal,?_,hvalue,heo,?_⟩
      · simp only [native_list,hrestore,List.map_setSlice!]
        change ((nativeBytes serialized.val).setSlice! off.val (nativeBytes (restorePath writtenPath).val)).take _ = _
        rw [hwrite,← hencoded]
        have hlen : (head ++ suffix).length = 1300 + 18*Sphincs.layerHeight l := by rw [List.length_append,hwlen,hpathlen]
        have hb : off.val + (head++suffix).length ≤ (nativeBytes serialized.val).length := by
          have hs : serialized.val.length = 9930 := serialized.property
          simp only [nativeBytes,List.length_map]
          omega
        have hp := overwrite_prefix (nativeBytes serialized.val) (head++suffix) off.val hb
        rw [hlen,hoff,← Nat.add_assoc,← hstep] at hp
        simpa only [hoff,native_list] using hp
      · omega
    convert hfull using 1; simp only [selectPath,lift,bind_ok,Aeneas.Std.bind_assoc,leaf,Node,lean_sphincs.alloy_primitives.bits.fixed.FixedBytes]

end RustCrypto.FullSign

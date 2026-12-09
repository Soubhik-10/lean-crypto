module
public import RustCrypto.Signing.Full.Buffer
public import RustCrypto.Signing.Full.Loop
public import RustCrypto.Serialization.Writer
public import RustCrypto.Verification.Layer.Index
@[expose] public section
open Aeneas Aeneas.Std Result

namespace RustCrypto.ParallelFinish
open RustCrypto.WotsChain
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

abbrev Pieces := Aeneas.Std.Array (Bool × Aeneas.Std.Array U8 1028#usize) 3#usize
abbrev Paths := Aeneas.Std.Array (Aeneas.Std.Array Node 10#usize) 3#usize

def layerBytes (pieces : Pieces) (paths : Paths)
    (layer : EthLib.Cryptography.Sphincs.Layer) : List U8 :=
  (pieces.val[layer.toNat]!).2.val ++
    Writer.headBytes (paths.val[layer.toNat]!) layer.height

theorem layer_bytes_length (pieces : Pieces) (paths : Paths)
    (layer : EthLib.Cryptography.Sphincs.Layer) :
    (layerBytes pieces paths layer).length = 1028 + 16 * layer.height := by
  unfold layerBytes
  rw [List.length_append, Writer.prefix_length]
  · simp [Nat.mul_comm]
  · cases layer <;> decide

def assembleStages (pieces : Pieces) (paths : Paths) :
    List EthLib.Cryptography.Sphincs.Layer → List U8 → Except Nat (List U8)
  | [], written => .ok written
  | layer :: rest, written =>
      if (pieces.val[layer.toNat]!).1 then
        assembleStages pieces paths rest (written ++ layerBytes pieces paths layer)
      else .error layer.toNat

def assembly (rho : Node) (forest : Aeneas.Std.Array U8 4224#usize)
    (pieces : Pieces) (paths : Paths) : Except Nat (List U8) :=
  assembleStages pieces paths FullSign.stages (rho.val ++ forest.val)

def sourceResult :
    core.result.Result (Aeneas.Std.Array U8 7740#usize) lean_sphincs.signing.SignError →
      Except Nat (List U8)
  | .Ok bytes => .ok bytes.val
  | .Err (.CounterExhausted layer) => .error layer.val

theorem assembly_first_failure (rho : Node) (forest : Aeneas.Std.Array U8 4224#usize)
    (pieces : Pieces) (paths : Paths) :
    assembly rho forest pieces paths =
      if (pieces.val[0]!).1 then
        if (pieces.val[1]!).1 then
          if (pieces.val[2]!).1 then
            .ok (rho.val ++ forest.val ++ layerBytes pieces paths .bottom ++
              layerBytes pieces paths .middle ++ layerBytes pieces paths .top)
          else .error 2
        else .error 1
      else .error 0 := by
  simp [assembly, FullSign.stages, assembleStages, EthLib.Cryptography.Sphincs.Layer.toNat,
    List.append_assoc]

@[step] theorem body_done (pieces : Pieces) (paths : Paths)
    (bytes : Aeneas.Std.Array U8 7740#usize) (offset stage : Usize)
    (finished : 3 ≤ stage.val) :
    lean_sphincs.signing_tasks.finish_signature_loop.body pieces paths bytes offset stage
      ⦃ out => out = .done (.Ok bytes) ⦄ := by
  have stop : ¬ stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
    simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val, RustIndex.layer_heights_eq]
    scalar_tac
  unfold lean_sphincs.signing_tasks.finish_signature_loop.body
  simp only [lift, bind_ok, ite_eq_right stop, WP.spec_ok]

@[step] theorem body_failure (pieces : Pieces) (paths : Paths)
    (bytes : Aeneas.Std.Array U8 7740#usize) (offset stage : Usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (atLayer : stage.val = layer.toNat)
    (failed : (pieces.val[layer.toNat]!).1 = false) :
    lean_sphincs.signing_tasks.finish_signature_loop.body pieces paths bytes offset stage
      ⦃ out => match out with
        | .done result => sourceResult result = .error layer.toNat
        | .cont _ => False ⦄ := by
  have bound : stage.val < 3 := by rw [atLayer]; cases layer <;> decide
  have run : stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
    simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val, RustIndex.layer_heights_eq]
    scalar_tac
  unfold lean_sphincs.signing_tasks.finish_signature_loop.body
  simp only [lift, bind_ok, ite_eq_left run]
  step as ⟨flag, wots, selected⟩
  have selectedPiece : (flag, wots) = pieces.val[layer.toNat]! := by
    rw [←atLayer, getElem!_pos _ stage.val (by scalar_tac)]
    exact selected
  have selectedFlag : flag = (pieces.val[layer.toNat]!).1 := congrArg Prod.fst selectedPiece
  rw [selectedFlag, failed]
  simp only [sourceResult]
  step*

@[step] theorem body_success (pieces : Pieces) (paths : Paths)
    (bytes : Aeneas.Std.Array U8 7740#usize) (sourceOffset stage : Usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (written : List U8)
    (atLayer : stage.val = layer.toNat) (atOffset : sourceOffset.val = FullSign.offset layer)
    (succeeded : (pieces.val[layer.toNat]!).1 = true)
    (prefixBytes : bytes.val.take sourceOffset.val = written) :
    lean_sphincs.signing_tasks.finish_signature_loop.body pieces paths bytes sourceOffset stage
      ⦃ out => match out with
        | .cont (nextBytes, nextOffset, nextStage) =>
            nextOffset.val = sourceOffset.val + 1028 + 16 * layer.height ∧
            nextStage.val = layer.toNat + 1 ∧
            nextBytes.val.take nextOffset.val = written ++ layerBytes pieces paths layer
        | .done _ => False ⦄ := by
  have bound : stage.val < 3 := by rw [atLayer]; cases layer <;> decide
  have capacity := FullSign.layer_offset_bound layer
  have heightBound := FullSign.layer_height_bound layer
  have run : stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
    simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val, RustIndex.layer_heights_eq]
    scalar_tac
  unfold lean_sphincs.signing_tasks.finish_signature_loop.body
  simp only [lift, bind_ok, ite_eq_left run]
  step as ⟨flag, wots, selected⟩
  have selectedPiece : (flag, wots) = pieces.val[layer.toNat]! := by
    rw [←atLayer, getElem!_pos _ stage.val (by scalar_tac)]
    exact selected
  have selectedFlag : flag = (pieces.val[layer.toNat]!).1 := congrArg Prod.fst selectedPiece
  have selectedWots : wots = (pieces.val[layer.toNat]!).2 := congrArg Prod.snd selectedPiece
  rw [selectedFlag, succeeded, selectedWots]
  rw [ite_eq_left rfl]
  step as ⟨height, heightEq⟩
  have exactHeight : height = stepWord layer.height := by
    have value : height = lean_sphincs.params.LAYER_HEIGHTS.val[stage.val]! := by
      rw [getElem!_pos _ stage.val (by scalar_tac)]
      exact heightEq
    rw [value, atLayer, FullSign.height_index]
  rw [exactHeight]
  simp only [lean_sphincs.params.NODE_BYTES]
  have castHeight : (UScalar.cast .Usize (stepWord layer.height)).val = layer.height := by
    rw [UScalar.cast_val_eq, LayerInput.height_word_val]
    have platform := System.Platform.numBits_eq
    cases platform <;> scalar_tac
  step as ⟨pathSize, pathSizeEq⟩
  have pathSizeVal : pathSize.val = 16 * layer.height := by scalar_tac
  step with FullSign.wots_size_spec as ⟨wotsSize, wotsSizeEq⟩
  rw [wotsSizeEq]
  step as ⟨layerSize, layerSizeEq⟩
  have layerSizeVal : layerSize.val = 1028 + 16 * layer.height := by scalar_tac
  step as ⟨endOffset, endOffsetEq⟩
  have endOffsetVal : endOffset.val = sourceOffset.val + 1028 + 16 * layer.height := by scalar_tac
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨output, restore, outputEq, outputLen, restoreEq⟩
  have outputSize : output.val.length = 1028 + 16 * layer.height := by
    dsimp only [Slice.length] at outputLen
    omega
  step as ⟨wotsOutput, restoreWots, wotsOutputEq, wotsOutputLen, restoreWotsEq⟩
  step as ⟨copiedWots, copiedWotsEq⟩
  step as ⟨pathOutput, restorePath, pathOutputEq, pathOutputLen, restorePathEq⟩
  have pathOutputSize : pathOutput.val.length = 16 * layer.height := by
    dsimp only [Slice.length] at pathOutputLen
    rw [restoreWotsEq, copiedWotsEq, List.length_setSlice!] at pathOutputLen
    omega
  step as ⟨path, pathEq⟩
  have exactPath : path = paths.val[layer.toNat]! := by
    rw [←atLayer, getElem!_pos _ stage.val (by scalar_tac)]
    exact pathEq
  rw [exactPath]
  step with Writer.write_nodes_spec (paths.val[layer.toNat]!) pathOutput as ⟨writtenPath, writtenPathEq⟩
  have pathBytesEq : writtenPath.val = Writer.headBytes (paths.val[layer.toNat]!) layer.height := by
    simpa [pathOutputSize, Nat.min_eq_right heightBound, Nat.mul_comm] using writtenPathEq
  step as ⟨nextStage, nextStageEq⟩
  refine ⟨endOffsetVal, by scalar_tac, ?_⟩
  have pathBytesLength := Writer.prefix_length (paths.val[layer.toNat]!) layer.height heightBound
  have wotsBytesLength : (pieces.val[layer.toNat]!).2.val.length = 1028 := by simp
  have layerOutput : (restorePath writtenPath).val = layerBytes pieces paths layer := by
    rw [restorePathEq, pathBytesEq, restoreWotsEq, copiedWotsEq]
    unfold layerBytes
    have size : output.val.length = (pieces.val[layer.toNat]!).2.val.length +
        (Writer.headBytes (paths.val[layer.toNat]!) layer.height).length := by
      rw [wotsBytesLength, pathBytesLength, outputSize]
      omega
    simpa only [wotsBytesLength, Aeneas.Std.Array.to_slice, Slice.from_val] using FullSign.overwrite_pair output.val
      (pieces.val[layer.toNat]!).2.val (Writer.headBytes (paths.val[layer.toNat]!) layer.height) size
  rw [restoreEq, layerOutput]
  have room : sourceOffset.val + (layerBytes pieces paths layer).length ≤ bytes.val.length := by
    rw [layer_bytes_length, atOffset]
    have size : bytes.val.length = 7740 := bytes.property
    omega
  have updated := FullSign.overwrite_prefix bytes.val (layerBytes pieces paths layer) sourceOffset.val room
  rw [layer_bytes_length] at updated
  simpa only [endOffsetVal, prefixBytes, Nat.add_assoc] using updated

def loopInvariant (pieces : Pieces) (paths : Paths) (expected : Except Nat (List U8)) :
    (Aeneas.Std.Array U8 7740#usize × Usize × Usize) → Prop
  | (bytes, offset, stage) =>
      stage.val ≤ 3 ∧ offset.val = FullSign.stageOffset stage.val ∧
        assembleStages pieces paths (FullSign.stages.drop stage.val)
          (bytes.val.take offset.val) = expected

@[step] theorem loop_spec (pieces : Pieces) (paths : Paths)
    (bytes : Aeneas.Std.Array U8 7740#usize) :
    lean_sphincs.signing_tasks.finish_signature_loop pieces paths bytes 4240#usize 0#usize
      ⦃ result => sourceResult result = assembleStages pieces paths FullSign.stages (bytes.val.take 4240) ⦄ := by
  let expected := assembleStages pieces paths FullSign.stages (bytes.val.take 4240)
  unfold lean_sphincs.signing_tasks.finish_signature_loop
  apply loop.spec_decr_nat
    (fun state : Aeneas.Std.Array U8 7740#usize × Usize × Usize => 3 - state.2.2.val)
    (loopInvariant pieces paths expected)
  · rintro ⟨currentBytes, currentOffset, currentStage⟩ ⟨stageBound, offsetEq, modelEq⟩
    by_cases running : currentStage.val < 3
    · have existsLayer : ∃ layer : EthLib.Cryptography.Sphincs.Layer,
          currentStage.val = layer.toNat := by
        have casesStage : currentStage.val = 0 ∨ currentStage.val = 1 ∨ currentStage.val = 2 := by omega
        rcases casesStage with h | h | h
        · exact ⟨.bottom, h⟩
        · exact ⟨.middle, h⟩
        · exact ⟨.top, h⟩
      obtain ⟨layer, atLayer⟩ := existsLayer
      have atOffset : currentOffset.val = FullSign.offset layer := by
        rw [offsetEq, atLayer, FullSign.stage_offset]
      cases status : (pieces.val[layer.toNat]!).1 with
      | false =>
          apply WP.spec_mono (body_failure pieces paths currentBytes currentOffset currentStage layer atLayer status)
          intro result resultEq
          cases result with
          | cont _ => exact False.elim resultEq
          | done result =>
              rw [atLayer, FullSign.stage_list, assembleStages, status] at modelEq
              exact resultEq.trans modelEq
      | true =>
          apply WP.spec_mono (body_success pieces paths currentBytes currentOffset currentStage layer
            (currentBytes.val.take currentOffset.val) atLayer atOffset status rfl)
          intro result resultEq
          cases result with
          | done _ => exact False.elim resultEq
          | cont state =>
              rcases state with ⟨nextBytes, nextOffset, nextStage⟩
              rcases resultEq with ⟨nextOffsetEq, nextStageEq, nextPrefix⟩
              refine ⟨?_, by dsimp; omega⟩
              refine ⟨by omega, ?_, ?_⟩
              · rw [nextOffsetEq, nextStageEq, FullSign.next_stage_offset, atOffset]
              · rw [atLayer, FullSign.stage_list, assembleStages, status] at modelEq
                rw [nextStageEq, nextPrefix]
                exact modelEq
    · have finished : currentStage.val = 3 := by omega
      apply WP.spec_mono (body_done pieces paths currentBytes currentOffset currentStage (by omega))
      intro result resultEq
      subst result
      have endOffset : currentOffset.val = 7740 := by rw [offsetEq, finished]; rfl
      have allBytes : currentBytes.val.length ≤ 7740 := Nat.le_of_eq currentBytes.property
      change Except.ok currentBytes.val = expected
      have completed : assembleStages pieces paths (FullSign.stages.drop 3)
          (currentBytes.val.take 7740) = expected := by
        simpa only [finished, endOffset] using modelEq
      have noStages : FullSign.stages.drop 3 = [] := rfl
      rw [noStages, assembleStages, List.take_of_length_le allBytes] at completed
      exact completed
  · exact ⟨by scalar_tac, rfl, rfl⟩

@[step] theorem finish_signature_spec (rho : Node) (forest : Aeneas.Std.Array U8 4224#usize)
    (pieces : Pieces) (paths : Paths) :
    lean_sphincs.signing_tasks.finish_signature rho forest pieces paths
      ⦃ result => sourceResult result = assembly rho forest pieces paths ⦄ := by
  unfold lean_sphincs.signing_tasks.finish_signature
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨rhoOutput, restoreRho, rhoOutputEq, rhoOutputLen, restoreRhoEq⟩
  step as ⟨copiedRho, copiedRhoEq⟩
  step with FullSign.fors_size_spec as ⟨forestSize, forestSizeEq⟩
  rw [forestSizeEq]
  step as ⟨forestEnd, forestEndEq⟩
  have forestEndVal : forestEnd = 4240#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  rw [forestEndVal]
  step as ⟨forestOutput, restoreForest, forestOutputEq, forestOutputLen, restoreForestEq⟩
  simp only [lift, bind_ok]
  step as ⟨copiedForest, copiedForestEq⟩
  step as ⟨offset, offsetEq⟩
  have exactOffset : offset = 4240#usize := by apply UScalar.eq_of_val_eq; scalar_tac
  rw [exactOffset]
  step with loop_spec pieces paths (restoreForest copiedForest) as ⟨result, resultEq⟩
  rw [resultEq]
  unfold assembly
  congr 1
  rw [restoreForestEq, copiedForestEq, restoreRhoEq, copiedRhoEq]
  simp only [Aeneas.Std.Array.to_slice, Slice.from_val]
  let zeros : Aeneas.Std.Array U8 7740#usize := Aeneas.Std.Array.repeat 7740#usize 0#u8
  change ((zeros.val.setSlice! 0 rho.val).setSlice! 16 forest.val).take 4240 = rho.val ++ forest.val
  have zeroLength : zeros.val.length = 7740 := zeros.property
  have rhoLength : rho.val.length = 16 := rho.property
  have forestLength : forest.val.length = 4224 := forest.property
  have firstPrefix := FullSign.overwrite_prefix zeros.val rho.val 0 (by omega)
  have rhoPrefix : (zeros.val.setSlice! 0 rho.val).take 16 = rho.val := by
    simpa only [rhoLength, Nat.zero_add, List.take_zero, List.nil_append] using firstPrefix
  have room : 16 + forest.val.length ≤ (zeros.val.setSlice! 0 rho.val).length := by
    rw [List.length_setSlice!]
    omega
  have forestPrefix := FullSign.overwrite_prefix (zeros.val.setSlice! 0 rho.val) forest.val 16 room
  simpa only [forestLength, Nat.reduceAdd, rhoPrefix] using forestPrefix

end RustCrypto.ParallelFinish

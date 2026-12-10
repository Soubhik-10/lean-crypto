module
public import RustCrypto.Fors.Forest.Model
public import RustCrypto.Fors.Forest.Read
public import RustCrypto.Fors.Batch.Full
public import RustCrypto.Hash.Batch.AppendNodes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

def treeAt (start : Usize) (lane : Fin width) (hstart : start.val+width ≤ 28) :
    Sphincs.ForsTreeIndex :=
  ⟨start.val+lane.val,by
    change start.val+lane.val < 28
    have hl : lane.val < width := lane.isLt
    omega⟩

@[step] theorem forest_body_spec (reader : Slice U8) (roots : List U8)
    (addresses : Aeneas.Std.Array Address 2#usize) (digest : Sphincs.MessageDigest)
    (seed : Node) (idx : Sphincs.Index) (start : Usize) (hstart : start.val+width ≤ 28)
    (hreader : 396 ≤ reader.val.length)
    (hframes : ∀ j : Fin width, ForsBatch.forsFrame (addresses[j.val]!) seed idx) :
    lean_sphincs.fors.recover_trees_loop.body (ForsDigest.digestBytes digest) reader roots addresses start ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextReader,nextRoots,nextAddresses,nextStart) =>
          nextStart.val = start.val+width ∧ nextReader.val = reader.val.drop 396 ∧
          ∃ nodes : Aeneas.Std.Array Node 2#usize,
            nextRoots = roots ++ nodes.val.flatMap (fun node => node.val) ∧
            (∀ j : Fin width, nativeNode (nodes[j.val]!) =
              Sphincs.Verification.forsTreeRecover (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx
                (treeAt start j hstart) (Sphincs.digestForsLeaves digest (treeAt start j hstart))
                (ForsBatch.nativeOpening (openingAt reader.val (198*j.val)))) ∧
            (∀ j : Fin width, ForsBatch.forsFrame (nextAddresses[j.val]!) seed idx) ⦄ := by
  unfold lean_sphincs.fors.recover_trees_loop.body
  have hrange : start < lean_sphincs.params.FORS_TREES := by
    simp only [lean_sphincs.params.FORS_TREES]
    have hw : 0 < width := by decide
    scalar_tac
  simp only [ite_eq_left hrange]
  rw [RustParser.take_success 396#usize reader hreader]
  simp only [Aeneas.Std.uncurry,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step as ⟨slice,hslice⟩
  rw [hslice]
  simp only [core.slice.Slice.as_chunks]
  have hn : ¬(198#usize).val = 0 := by decide
  simp only [ite_eq_right hn]
  step with first_batch_spec (RustParser.readPrefix 396#usize reader hreader) as ⟨openingOption,batch,hbatchOption,hbatch⟩
  rw [hbatchOption]
  step with position_array_spec (ForsDigest.digestBytes digest) start hstart as ⟨positions,hpositions⟩
  have hp : ∀ j : Fin width, (positions[j.val]!).val =
      (treeAt start j hstart).val * 1024 + (Sphincs.digestForsLeaves digest (treeAt start j hstart)).val := by
    intro j
    have hs := ForsDigest.selected_eq digest (treeAt start j hstart)
    exact (hpositions j.val j.isLt).trans (congrArg (fun x => (start.val+j.val)*1024+x) hs)
  step with ForsBatch.recover_batch_statement_spec addresses batch positions seed idx
    (fun j => treeAt start j hstart) (fun j => Sphincs.digestForsLeaves digest (treeAt start j hstart)) hp hframes
    as ⟨nodes,nextAddresses,hrecovered⟩
  step with RustCrypto.AppendNodes.append_nodes_spec nodes roots as ⟨nextRoots,hnextRoots⟩
  step as ⟨nextStart,hnextStart⟩ by simp only [lean_sphincs.hash.batch.WIDTH]; scalar_tac
  refine ⟨?_,?_,nodes,hnextRoots,?_,?_⟩
  · have hw : (2#usize).val = width := rfl
    simpa only [lean_sphincs.hash.batch.WIDTH,hw] using hnextStart
  · have hsize : (396#usize).val = 396 := rfl
    simp only [RustParser.readSuffix,Slice.from_val,hsize]
  · intro j
    have hb : batch[j.val]! = openingAt reader.val (198*j.val) := by
      apply Aeneas.Std.Array.ext
      rw [hbatch j.val j.isLt,openingAt_val _ _ (by have hj := j.isLt; simp only [width] at hj; omega)]
      simp only [RustParser.readPrefix,Aeneas.Std.Array.from_val]
      have hsize : (396#usize).val = 396 := rfl
      rw [hsize,List.drop_take,List.take_take,Nat.min_eq_left (by have hj := j.isLt; simp only [width] at hj; omega)]
    simpa only [hb] using (hrecovered j).1
  · intro j
    exact (hrecovered j).2

end RustCrypto.ForsForest

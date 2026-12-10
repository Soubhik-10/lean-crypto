module
public import RustCrypto.Wots.Recovery.Layout
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.TweakableBridge

theorem canonical_ends (bytes : List U8) (seed : Node) (layer tree leaf : Nat) (word : List Nat)
    (hb : 648 ≤ bytes.length) :
    let payload := (bytes.take 648).map (fun b => UInt8.ofBitVec b.bv)
    ((Sphincs.chunks payload Sphincs.valueBytes).zipIdx.mapM (m := Id) fun (value,i) =>
      Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf i value
        (word.getD i 0) (Sphincs.chainLength-1)) = List.ofFn (endVector bytes word seed layer tree leaf) := by
  intro payload
  have hlen : payload.length = 648 := by simp [payload,List.length_take,Nat.min_eq_left hb]
  rw [show ((Sphincs.chunks payload Sphincs.valueBytes).zipIdx.mapM (m := Id) fun (value,i) =>
    Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf i value
      (word.getD i 0) (Sphincs.chainLength-1)) = _ from List.idRun_mapM]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_zipIdx,Sphincs.chunks,Sphincs.valueBytes,List.length_range,hlen,List.length_ofFn]
  · intro i hi hj
    have hr : i < 36 := by simpa only [List.length_ofFn] using hj
    simp only [Sphincs.chunks,Sphincs.valueBytes,List.getElem_map,List.getElem_range,List.getElem_zipIdx,
      List.getElem_ofFn,Nat.zero_add,endVector,Id.run,Sphincs.chainLength,payload,List.map_take,List.map_drop]
    congr 1
    rw [List.drop_take,List.take_take,Nat.min_eq_left (by omega)]

end RustCrypto.WotsRecover

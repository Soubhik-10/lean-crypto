module
public import RustCrypto.Signing.Full.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open Sphincs (Layer Index LayerSignature)
open Sphincs.KeyGenerationAndSigning (ExpandedKey signLayer treeLevels levelNode otsSign otsSignFrom layerSignatures)
set_option maxRecDepth 4096

abbrev topLevels (key : ExpandedKey) :=
  treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key Sphincs.topLayer 0

theorem top_tree (idx : Index) : Sphincs.treeOfIndex Sphincs.topLayer idx = 0 := by
  apply Fin.ext
  change idx.val / 67108864 = 0
  exact Nat.div_eq_of_lt idx.isLt

theorem release_layer (key : ExpandedKey) (idx : Index) (l : Layer) (msg : Sphincs.Digest) :
    signLayer (m := Id) LeanVM.Semantics.keccakF1600 key (topLevels key) idx l msg =
      (otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx) (Sphincs.leafOfIndex l idx)
        msg Sphincs.encodingAttemptLimit 0).map (fun cv => (layerSignature key idx l cv.1 cv.2, rootValue key idx l)) := by
  unfold signLayer otsSign
  simp only [Bind.bind, Pure.pure]
  cases hc : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx) (Sphincs.leafOfIndex l idx)
      msg Sphincs.encodingAttemptLimit 0 with
  | none => rfl
  | some cv =>
    obtain ⟨c,v⟩ := cv
    by_cases ht : l = Sphincs.topLayer
    · subst l
      simp only [Option.map_some]
      unfold layerSignature rootValue pathValue
      rw [top_tree]
      simp only [ite_true]
    · simp only [ite_eq_right ht, Option.map_some]
      rfl

def signedLayers (key : ExpandedKey) (idx : Index) (msg : Sphincs.Digest) : Option ((l : Layer) → LayerSignature l) := do
  let (b,rb) ← signLayer (m := Id) LeanVM.Semantics.keccakF1600 key (topLevels key) idx 0 msg
  let (m,rm) ← signLayer (m := Id) LeanVM.Semantics.keccakF1600 key (topLevels key) idx 1 rb
  let (t,_) ← signLayer (m := Id) LeanVM.Semantics.keccakF1600 key (topLevels key) idx 2 rm
  return layerSignatures b m t

private theorem layers_bytes (b : LayerSignature 0) (m : LayerSignature 1) (t : LayerSignature 2) :
    (List.ofFn fun l => (layerSignatures b m t l).toBytes).flatten = b.toBytes ++ m.toBytes ++ t.toBytes := by
  have rows : (List.ofFn fun l => (layerSignatures b m t l).toBytes) = [b.toBytes,m.toBytes,t.toBytes] := by
    apply List.ext_getElem
    · simp [Sphincs.layerCount]
    · intro i hi hj
      rw [List.getElem_ofFn]
      simp only [List.length_cons,List.length_nil] at hj
      interval_cases i <;> rfl
  rw [rows]
  simp [List.append_assoc]

/-- At the public counter limit the translated layer model emits the release's three signatures, in order. -/
theorem runStages_release (key : ExpandedKey) (idx : Index) (msg : Sphincs.Digest) (written : List UInt8) :
    (runStages key idx Sphincs.encodingAttemptLimit stages msg written).toOption =
      (signedLayers key idx msg).map (fun sig => written ++ (List.ofFn fun l => (sig l).toBytes).flatten) := by
  unfold signedLayers stages
  simp only [runStages,release_layer]
  cases b : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx)
      msg Sphincs.encodingAttemptLimit 0 with
  | none => rfl
  | some bp =>
    obtain ⟨bc,bv⟩ := bp
    simp only [Option.map_some, Option.bind_some, Bind.bind]
    cases m : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key 1 (Sphincs.treeOfIndex 1 idx) (Sphincs.leafOfIndex 1 idx)
        (rootValue key idx 0) Sphincs.encodingAttemptLimit 0 with
    | none => rfl
    | some mp =>
      obtain ⟨mc,mv⟩ := mp
      simp only [Option.map_some, Option.bind_some]
      cases t : otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key 2 (Sphincs.treeOfIndex 2 idx) (Sphincs.leafOfIndex 2 idx)
          (rootValue key idx 1) Sphincs.encodingAttemptLimit 0 with
      | none => rfl
      | some tp =>
        obtain ⟨tc,tv⟩ := tp
        simp only [Option.map_some, Option.bind_some, Pure.pure, Except.toOption, layers_bytes, List.append_assoc]

end RustCrypto.FullSign

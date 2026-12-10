module
public import RustCrypto.Signing.Full.Path
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxRecDepth 4096
open Sphincs.KeyGenerationAndSigning (ExpandedKey)

def selectPath (secret : Aeneas.Std.Array U8 32#usize) (cache : lean_sphincs.tree.TopTree)
    (address : Address) (node : Node) (output : Slice U8) (stage : Usize) (height leaf : U32) :
    Result (Address × Node × Slice U8 × Aeneas.Std.Array Node 10#usize) := do
  let fb ← alloy_primitives.bits.fixed.FixedBytes.ZERO 18#usize
  let path := Aeneas.Std.Array.repeat 10#usize fb
  let s3 ← lift (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS)
  let i8 ← Slice.len s3 - 1#usize
  if stage = i8 then
    let path2 ← lean_sphincs.tree.TopTree.path cache leaf
    ok (address,node,output,path2)
  else
    let i9 ← lift (UScalar.cast .Usize height)
    let (s4,back) ← core.array.Array.index_mut (core.ops.index.IndexMutSlice
      (core.slice.index.SliceIndexRangeToUsizeSlice Node)) path { «end» := i9 }
    let (node2,address4,s5) ← lean_sphincs.tree.build_xmss address secret height leaf s4
    ok (address4,node2,output,back s5)

theorem select_path_spec (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer)
    (seed node : Node) (secret : Aeneas.Std.Array U8 32#usize) (a : Address) (out : Slice U8)
    (cache : lean_sphincs.tree.TopTree) (stage : Usize) (hstage : stage.val = l.val)
    (hframe : a.val.take 27 = treePrefix seed l (Sphincs.treeOfIndex l idx)) (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (htop : l = Sphincs.topLayer → lean_sphincs.tree.TopTree.path cache (stepWord (Sphincs.leafOfIndex l idx).val)
      ⦃ path => path.val.map nativeNode = List.ofFn (pathValue key idx l) ⦄) :
    selectPath secret cache a node out stage (stepWord (Sphincs.layerHeight l)) (stepWord (Sphincs.leafOfIndex l idx).val) ⦃ res =>
      res.1.val.take 27 = a.val.take 27 ∧ (l ≠ Sphincs.topLayer → nativeNode res.2.1 = rootValue key idx l) ∧
      res.2.2.1 = out ∧ (res.2.2.2.val.take (Sphincs.layerHeight l)).map nativeNode = List.ofFn (pathValue key idx l) ⦄ := by
  let leaf := Sphincs.leafOfIndex l idx
  have hh : Sphincs.layerHeight l ≤ 10 := by unfold Sphincs.layerHeight; split <;> decide
  have hleaf : leaf.val < 2^Sphincs.layerHeight l := Nat.mod_lt _ (Nat.two_pow_pos _)
  have bound : leaf.val < 1024 := leaf.isLt
  have hv : (stepWord leaf.val).val = leaf.val := Nat.mod_eq_of_lt (by omega)
  unfold selectPath
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,lift,bind_ok]
  step as ⟨last,hlast⟩
  have hl : last.val = 2 := by
    simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq] at hlast
    scalar_tac
  by_cases h : l = Sphincs.topLayer
  · have hs : stage = last := by apply UScalar.eq_of_val_eq; rw [hstage,hl,h]; rfl
    rw [ite_eq_left hs]
    step with htop h as ⟨path,hpath⟩
    refine ⟨fun n => (n h).elim,?_⟩
    have hlen : path.val.length ≤ Sphincs.layerHeight l := by rw [h]; exact Nat.le_of_eq path.property
    rw [List.take_of_length_le hlen]
    exact hpath
  · have hs : stage ≠ last := by
      intro e
      exact h (Fin.ext (hstage.symm.trans ((congrArg UScalar.val e).trans hl)))
    rw [ite_eq_right hs]
    have hcast : (UScalar.cast .Usize (stepWord (Sphincs.layerHeight l))).val = Sphincs.layerHeight l := by
      rw [UScalar.cast_val_eq,LayerInput.height_word_val]
      exact Nat.mod_eq_of_lt (by have hp := System.Platform.numBits_eq; cases hp <;> scalar_tac)
    step as ⟨path,back,hp,hlen,hback⟩
    have hpl : path.val.length = (stepWord (Sphincs.layerHeight l)).val := by
      dsimp only [Slice.length] at hlen
      rw [hcast] at hlen
      rw [LayerInput.height_word_val]
      exact hlen
    step with BuildRoot.build_xmss_path_statement key a seed secret l (Sphincs.treeOfIndex l idx)
      (stepWord (Sphincs.layerHeight l)) (stepWord leaf.val) path (LayerInput.height_word_val l)
      (by rw [hv,LayerInput.height_word_val]; exact hleaf) hpl hpk hsk hframe as ⟨root,next,p,hr,hf,hvpath⟩
    refine ⟨hf.trans hframe.symm,fun _ => ?_,?_⟩
    · rw [LayerInput.height_word_val] at hr
      exact hr
    · rw [hback]
      have hlen' : p.val.length = Sphincs.layerHeight l := by
        have e := congrArg List.length hvpath
        rw [List.length_map, List.length_ofFn, LayerInput.height_word_val] at e
        exact e
      have hrange : p.val.length ≤ (Aeneas.Std.Array.repeat 10#usize (Aeneas.Std.Array.repeat 18#usize 0#u8)).val.length := by
        simp only [Aeneas.Std.Array.repeat_val,List.length_replicate]
        change p.val.length ≤ 10
        omega
      let original := Aeneas.Std.Array.repeat 10#usize (Aeneas.Std.Array.repeat 18#usize 0#u8)
      have take_patch {α : Type} (xs ys : List α) (h : ys.length ≤ xs.length) :
          (xs.setSlice! 0 ys).take ys.length = ys := by
        simp [List.setSlice!, Nat.min_eq_left h]
      change ((original.val.setSlice! 0 p.val).take (Sphincs.layerHeight l)).map nativeNode = _
      have ht := take_patch original.val p.val hrange
      rw [hlen'] at ht
      rw [ht]
      have hs : (stepWord (Sphincs.leafOfIndex l idx).val).val = (Sphincs.leafOfIndex l idx).val := hv
      unfold pathValue
      simpa only [BuildRoot.siblingIndex, Nat.shiftRight_eq_div_pow, hs, Fin.val_cast, LayerInput.height_word_val] using hvpath
end RustCrypto.FullSign

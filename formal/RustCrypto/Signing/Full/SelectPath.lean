module
public import RustCrypto.Signing.Full.Path
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxRecDepth 4096


def selectPath (secret : Aeneas.Std.Array U8 32#usize) (cache : lean_sphincs.tree.TopTree)
    (address : Address) (node : Node) (output : Slice U8) (stage : Usize) (height leaf : U32) :
    Result (Address × Node × Slice U8 × Aeneas.Std.Array Node 18#usize) := do
  let fb ← alloy_primitives.bits.fixed.FixedBytes.ZERO 18#usize
  let path := Aeneas.Std.Array.repeat 18#usize fb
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

theorem select_path_spec (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3)
    (seed node : Node) (secret : Aeneas.Std.Array U8 32#usize) (a : Address) (out : Slice U8)
    (cache : lean_sphincs.tree.TopTree) (stage : Usize) (hstage : stage.val = l.val)
    (hframe : a.val.take 27 = treePrefix seed l.val (Sphincs.position idx l.val).1) (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (htop : l.val = 2 → lean_sphincs.tree.TopTree.path cache (stepWord (Sphincs.position idx l.val).2)
      ⦃ path => path.val.map nativeNode = pathValues key idx l ⦄) :
    selectPath secret cache a node out stage (stepWord (Sphincs.layerHeights.getD l.val 0))
        (stepWord (Sphincs.position idx l.val).2) ⦃ res =>
      res.1.val.take 27 = a.val.take 27 ∧ (l.val ≠ 2 → nativeNode res.2.1 = rootValue key idx l) ∧
      res.2.2.1 = out ∧ (res.2.2.2.val.take (Sphincs.layerHeights.getD l.val 0)).map nativeNode = pathValues key idx l ⦄ := by
  let leaf := (Sphincs.position idx l.val).2
  let height := Sphincs.layerHeights.getD l.val 0
  have hleaf : leaf < 2^height := Nat.mod_lt _ (Nat.two_pow_pos _)
  have hh := height_le l
  have hv : (stepWord leaf).val = leaf := Nat.mod_eq_of_lt (by
    have hb : 2^height ≤ 2^18 := Nat.pow_le_pow_right (by decide) hh
    omega)
  unfold selectPath
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,lift,bind_ok]
  step as ⟨last,hlast⟩
  have hl : last.val = 2 := by
    simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq] at hlast
    scalar_tac
  by_cases h : l.val = 2
  · have hs : stage = last := by apply UScalar.eq_of_val_eq; omega
    rw [ite_eq_left hs]
    step with htop h as ⟨path,hpath⟩
    refine ⟨fun n => (n h).elim,?_⟩
    have hlen : path.val.length ≤ Sphincs.layerHeights.getD l.val 0 := by rw [h]; exact Nat.le_of_eq path.property
    rw [List.take_of_length_le hlen]
    exact hpath
  · have hs : stage ≠ last := by intro e; exact h (hstage.symm.trans ((congrArg UScalar.val e).trans hl))
    rw [ite_eq_right hs]
    have hlow : l.val < Sphincs.topLayer := by change l.val < 2; have := l.isLt; omega
    have hsmall : height ≤ 10 := by
      obtain ⟨n,hn⟩ := l
      change n < 2 at hlow
      interval_cases n <;> change 5 ≤ 10 <;> decide
    have hcast : (UScalar.cast .Usize (stepWord height)).val = height := by
      rw [UScalar.cast_val_eq, LayerInput.height_word_val]
      exact Nat.mod_eq_of_lt (by have hp := System.Platform.numBits_eq; cases hp <;> scalar_tac)
    step as ⟨path,back,hp,hlen,hback⟩
    have hpl : path.val.length = (stepWord height).val := by
      dsimp only [Slice.length] at hlen
      rw [LayerInput.height_word_val]
      exact hlen.trans hcast
    step with BuildRoot.build_xmss_path_statement key a seed secret l.val (Sphincs.position idx l.val).1
      (stepWord height) (stepWord leaf) path (by rw [LayerInput.height_word_val]; exact hsmall)
      (by rw [hv,LayerInput.height_word_val]; exact hleaf) hpl hpk hsk hframe as ⟨root,next,p,hr,hf,hvpath⟩
    refine ⟨hf.trans hframe.symm,fun _ => ?_,?_⟩
    · rw [LayerInput.height_word_val] at hr
      exact hr
    · have hn : p.val.length = height := by
        simpa only [List.length_map, List.length_ofFn, LayerInput.height_word_val] using congrArg List.length hvpath
      rw [hback]
      have ht {α : Type} (xs ys : List α) (h : ys.length ≤ xs.length) :
          (xs.setSlice! 0 ys).take ys.length = ys := by simp [List.setSlice!,Nat.min_eq_left h]
      let initial := Aeneas.Std.Array.repeat 18#usize (Aeneas.Std.Array.repeat 18#usize 0#u8)
      have hp' := ht initial.val p.val (by rw [hn]; change height ≤ 18; exact hh)
      rw [hn] at hp'
      change ((initial.val.setSlice! 0 p.val).take height).map nativeNode = _
      rw [hp', hvpath, pathValues, ite_eq_left hlow]
      change (stepWord (Sphincs.position idx l.val).2).val = (Sphincs.position idx l.val).2 at hv
      simp only [LayerInput.height_word_val, BuildRoot.siblingIndex, hv]
      apply List.ext_getElem <;> simp

end RustCrypto.FullSign

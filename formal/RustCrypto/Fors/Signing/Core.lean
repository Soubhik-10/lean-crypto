module
public import RustCrypto.Fors.Signing.Opening
public import RustCrypto.Fors.DigestBridge
public import RustCrypto.Serialization.Writer
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.ForsPrimitives
open Sphincs.KeyGenerationAndSigning (ExpandedKey forsTreeOpen)
set_option maxRecDepth 4096

abbrev asBytes (values : List U8) := values.map fun b => UInt8.ofBitVec b.bv

private theorem overwrite {α : Type} (input ins : List α) (n : Nat) (h : n + ins.length ≤ input.length) :
    input.setSlice! n ins = input.take n ++ ins ++ input.drop (n+ins.length) := by
  simp only [List.setSlice!, Nat.min_eq_left (show ins.length ≤ input.length - n by omega), List.take_length]

private theorem section_write (input head tail : List U8) (hi : input.length = 198)
    (hh : head.length = 18) (ht : tail.length = 180) :
    (input.setSlice! 0 head).setSlice! 18 tail = head ++ tail := by
  rw [overwrite input head 0 (by omega)]
  simp only [List.take_zero, List.nil_append, Nat.zero_add, hh]
  have hr : tail.length ≤ (input.drop 18).length := by simp only [List.length_drop, hi, ht]; omega
  have hp := Writer.replace_after_prefix head (input.drop 18) tail hr
  rw [hh] at hp
  rw [hp, List.drop_drop, ht, List.drop_eq_nil_iff.mpr (by omega), List.append_nil]

private theorem path_bytes (nodes : Aeneas.Std.Array Node 10#usize) (path : Fin 10 → Sphincs.Digest)
    (hpath : nodes.val.map nativeNode = List.ofFn path) :
    asBytes (Writer.headBytes nodes 10) = Sphincs.digestsPayload path := by
  have ht : nodes.val.take 10 = nodes.val := List.take_of_length_le (by simp)
  unfold Writer.headBytes Sphincs.digestsPayload
  rw [ht, ← hpath]
  simp only [asBytes, List.map_flatMap]
  apply Eq.trans _ (List.flatMap_map nativeNode (HashSig.littleEndianBytes 18) nodes.val).symm
  apply List.flatMap_congr
  intro node _
  exact (asBits_bytes node).symm

@[step] theorem opening_bytes_spec : lean_sphincs.params.FORS_OPENING_BYTES ⦃ out => out.val = 198 ⦄ := by
  unfold lean_sphincs.params.FORS_OPENING_BYTES
  simp only [lean_sphincs.params.FORS_HEIGHT, lean_sphincs.params.NODE_BYTES]
  step*

def reference (key : ExpandedKey) (idx : Sphincs.Index) (digest : Sphincs.MessageDigest)
    (tree : Sphincs.ForsTreeIndex) : Sphincs.Digest × Sphincs.ForsTreeOpening :=
  forsTreeOpen (m := Id) LeanVM.Semantics.keccakF1600 key idx tree (Sphincs.digestForsLeaves digest tree)

theorem body_spec (key : ExpandedKey) (idx : Sphincs.Index) (digest : Sphincs.MessageDigest)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (output : Slice U8) (roots : List U8) (kappa : Usize)
    (hkappa : kappa.val < 28) (hsize : 5544 ≤ output.val.length) (hframe : frame address seed idx)
    (hpk : nativeNode seed = key.publicSeed)
    (hsk : asBytes secret.val = key.secretSeed.bytes.toList) :
    lean_sphincs.fors.sign_loop.body secret (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) address output roots kappa ⦃ out =>
      match out with
      | .done _ => False
      | .cont (next, nextOutput, nextRoots, nextKappa) =>
          let ref := reference key idx digest ⟨kappa.val,hkappa⟩
          nextKappa.val = kappa.val+1 ∧ frame next seed idx ∧
          asBytes nextOutput.val = (asBytes output.val).take (198*kappa.val) ++ ref.2.toBytes ++
            (asBytes output.val).drop (198*(kappa.val+1)) ∧
          asBytes nextRoots = asBytes roots ++ HashSig.littleEndianBytes 18 ref.1 ⦄ := by
  let tree : Sphincs.ForsTreeIndex := ⟨kappa.val,hkappa⟩
  let bytes := ForsDigest.digestBytes digest
  unfold lean_sphincs.fors.sign_loop.body
  simp only [lean_sphincs.params.FORS_TREES, lean_sphincs.params.FORS_HEIGHT, alloy_primitives.bits.fixed.FixedBytes.ZERO]
  have hrun : kappa < 28#usize := by scalar_tac
  rw [ite_eq_left hrun]
  iterate 17 step
  have hat : «at».val = kappa.val*10/8 := by scalar_tac
  have hi2 : i2.val = kappa.val*10/8+1 := by scalar_tac
  have hi4 : i4.val = kappa.val*10/8+2 := by scalar_tac
  have hmask : i12 = 1023#u32 := by scalar_tac
  have hshift : i9.val = 14-(kappa.val*10)%8 := by scalar_tac
  have h1 : i1 = bytes.val[kappa.val*10/8]! := by
    rw [i1_post,← getElem!_pos bytes.val «at».val (by scalar_tac),hat]
  have h3 : i3 = bytes.val[kappa.val*10/8+1]! := by
    rw [i3_post,← getElem!_pos bytes.val i2.val (by scalar_tac),hi2]
  have h5 : i5 = bytes.val[kappa.val*10/8+2]! := by
    rw [i5_post,← getElem!_pos bytes.val i4.val (by scalar_tac),hi4]
  have hmod (n : Nat) : n &&& 1023 = n % 1024 := by simpa using Nat.and_two_pow_sub_one_eq_mod n 10
  have hselected : selected.val = ForsDigest.selected bytes kappa.val := by
    rw [selected_post,UScalar.val_and,hmask, show (1023#u32).val = 1023 by rfl, hmod,i10_post,field_post,hshift,h1,h3,h5]
    rfl
  have hleaf := hselected.trans (ForsDigest.selected_eq digest tree)
  step with WotsSource.domain_spec as ⟨d,hd⟩
  step as ⟨cast,hcast⟩
  have hc : cast = stepWord tree.val := by
    apply UScalar.eq_of_val_eq
    change cast.val = tree.val % 4294967296
    rw [Nat.mod_eq_of_lt (by dsimp [tree]; omega)]
    scalar_tac
  rw [hc]
  have htword : (stepWord tree.val).val = tree.val := Nat.mod_eq_of_lt (by dsimp [tree]; omega)
  step with ForsPositions.shift_index_spec (stepWord tree.val) 10#u32 (by rw [htword]; exact hkappa)
    (by decide) as ⟨shifted, hsh⟩
  have hsv : shifted.val = tree.val * 1024 := by
    change shifted.val = (stepWord tree.val).val * 1024 at hsh
    rw [htword] at hsh
    exact hsh
  step with RustCrypto.set_position_spec as ⟨pos,hpos⟩
  rw [hd] at hpos
  step with start_reader key idx tree address pos seed secret shifted hsv hframe hpos hpk hsk as ⟨r,hr,hfr⟩
  step as ⟨cast2,hcast2⟩
  have hc2 : cast2 = stepWord tree.val := hcast2.trans (hcast.symm.trans hc)
  rw [hr,hc2]
  step as ⟨s,back,hs,hback⟩
  have hslen : s.val.length = 10 := by rw [hs]; simp
  have hop := tree_open_statement key idx tree (Sphincs.digestForsLeaves digest tree) pos seed secret selected s
    hleaf hslen hpk hfr
  unfold kindAt at hop
  step with hop as ⟨pair,next,nextPath,hroot,hsecret,hpath,hnext⟩
  rcases pair with ⟨root,chosenSecret⟩
  change nativeNode root = (reference key idx digest tree).1 at hroot
  change nativeNode chosenSecret = (reference key idx digest tree).2.secret at hsecret
  change nextPath.val.map nativeNode = List.ofFn (reference key idx digest tree).2.path at hpath
  have hpathLen : nextPath.val.length = 10 := by
    calc
      _ = Sphincs.forsTreeHeight := by simpa only [List.length_map, List.length_ofFn] using congrArg List.length hpath
      _ = 10 := rfl
  have harray : (back nextPath).val = nextPath.val := by
    rw [hback]
    apply Aeneas.Std.Array.from_slice_val
    simpa using hpathLen
  have hpathBytes := path_bytes (back nextPath) (reference key idx digest tree).2.path (by rw [harray]; exact hpath)
  simp only [Aeneas.Std.uncurry,alloy_primitives.utils.Keccak256.update,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,lean_sphincs.params.NODE_BYTES]
  iterate 5 step
  have hopen : opening.val.length = 198 := by scalar_tac
  step
  step
  have hhead : (index_mut_back1 s4).val = opening.val.setSlice! 0 chosenSecret.val := by
    rw [s2_post2,s4_post]
    simp only [Aeneas.Std.Array.to_slice,Slice.from_val]
  have hopenOne : (index_mut_back1 s4).length = 198 := by
    change (index_mut_back1 s4).val.length = 198
    rw [hhead,List.length_setSlice!,hopen]
  step
  step
  have hstart : i17.val = 198*kappa.val := by scalar_tac
  have hs5 : s5.val.length = 180 := by
    change s5.length = 180
    rw [s5_post1]
    change (index_mut_back1 s4).val.length - 18 = 180
    rw [hhead,List.length_setSlice!,hopen]
  have hcount : min 10 (s5.val.length/18) = 10 := by rw [hs5]; rfl
  have hs6 : s6.val = Writer.headBytes (back nextPath) 10 := by
    rw [s6_post,hcount]
    have hd : s5.val.drop 180 = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp only [Nat.reduceMul,hd,List.append_nil]
  have hn : chosenSecret.val.length = 18 := by simp
  have hns : (Writer.headBytes (back nextPath) 10).length = 180 :=
    Writer.prefix_length (back nextPath) 10 (by simp)
  have hsection : (index_mut_back2 s6).val = chosenSecret.val ++ Writer.headBytes (back nextPath) 10 := by
    rw [s5_post2,hhead,hs6]
    exact section_write _ _ _ hopen hn hns
  have hb (node : Node) : asBytes node.val = HashSig.littleEndianBytes 18 (nativeNode node) := (asBits_bytes node).symm
  have hencoded : asBytes (chosenSecret.val ++ Writer.headBytes (back nextPath) 10) =
      (reference key idx digest tree).2.toBytes := by
    rw [asBytes,List.map_append]
    change asBytes chosenSecret.val ++ asBytes (Writer.headBytes (back nextPath) 10) = _
    rw [hb,hsecret,hpathBytes]
    rfl
  refine ⟨i18_post,hnext,?_,?_⟩
  · rw [opening_post2]
    simp only [Slice.setSlice!, Slice.from_val]
    rw [hsection,asBytes,List.map_setSlice!,overwrite _ _ _ (by simp only [List.length_map,List.length_append,hn,hns]; omega)]
    simp only [List.length_map,List.length_append,hn,hns]
    rw [hstart, show 198*kappa.val+(18+180) = 198*(kappa.val+1) by omega]
    exact congrArg (fun value => _ ++ value ++ _) hencoded
  · simp only [Aeneas.Std.Array.to_slice, Slice.from_val, asBytes, List.map_append]
    exact congrArg _ ((hb root).trans (congrArg (HashSig.littleEndianBytes 18) hroot))

end RustCrypto.ForsSigning

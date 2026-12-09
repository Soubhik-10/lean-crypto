module
public import RustCrypto.Fors.Signing.Core
public import RustCrypto.Hash.ContextFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelFors
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.TreePrimitives RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- One actual independent FORS task returns the canonical root and opening bytes at its indexed slot. -/
@[step] theorem fors_tree_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (digest : Aeneas.Std.Array U8 34#usize) (idx : Nat)
    (kappa : Usize) (hkappa : kappa.val < 24) (hprefix : publicKey.val.take 16 = seed.val) :
    lean_sphincs.signing_tasks.fors_tree publicKey secret
      (treeWord (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).tree)
      (stepWord (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).leaf) digest kappa ⦃ out =>
      nativeNode out.1 = (ForsSigning.opening seed secret idx digest ⟨kappa.val,hkappa⟩).2 ∧
      ForsSigning.asBytes out.2.val = (EthLib.Cryptography.Sphincs.treeOpeningBytes
        (ForsSigning.opening seed secret idx digest ⟨kappa.val,hkappa⟩).1).toList ⦄ := by
  unfold lean_sphincs.signing_tasks.fors_tree
  step with ContextFrame.context_frame_spec publicKey seed hprefix as ⟨address,haddress⟩
  have hbottom : stepWord EthLib.Cryptography.Sphincs.Layer.bottom.toNat = 0#u32 := rfl
  have hscoped := ContextFrame.set_tree_frame_spec address seed .bottom .bottom 0
    (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).tree haddress
  rw [hbottom] at hscoped
  step with hscoped as ⟨treeAddress,htreeFrame⟩
  simp only [lean_sphincs.params.FORS_HEIGHT,alloy_primitives.bits.fixed.FixedBytes.ZERO]
  iterate 19 step
  have hat : «at».val = kappa.val*10/8 := by scalar_tac
  have hi2 : i2.val = kappa.val*10/8+1 := by scalar_tac
  have hi4 : i4.val = kappa.val*10/8+2 := by scalar_tac
  have hmask : i12 = 1023#u32 := by scalar_tac
  have hshift : i9.val = 14-(kappa.val*10)%8 := by scalar_tac
  have h1 : i1 = digest.val[kappa.val*10/8]! := by
    rw [i1_post,← getElem!_pos digest.val «at».val (by scalar_tac),hat]
  have h3 : i3 = digest.val[kappa.val*10/8+1]! := by
    rw [i3_post,← getElem!_pos digest.val i2.val (by scalar_tac),hi2]
  have h5 : i5 = digest.val[kappa.val*10/8+2]! := by
    rw [i5_post,← getElem!_pos digest.val i4.val (by scalar_tac),hi4]
  have hmod (n : Nat) : n &&& 1023 = n % 1024 := by
    simpa using Nat.and_two_pow_sub_one_eq_mod n 10
  have hselected : selected.val = ForsDigest.selected digest kappa.val := by
    rw [selected_post,UScalar.val_and,hmask]
    have hv : (1023#u32).val = 1023 := rfl
    rw [hv,hmod,i10_post,field_post,hshift,h1,h3,h5]
    rfl
  have hselectedBound : selected.val < 1024 := by
    rw [hselected]
    exact Nat.mod_lt _ (by decide)
  have hcast : i13 = stepWord kappa.val := by
    have hv : i13.val = kappa.val := by scalar_tac
    apply UScalar.eq_of_val_eq
    change i13.val = kappa.val % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    exact hv
  rw [hcast]
  have hslen : s.val.length = 10 := by rw [s_post]; simp
  let tree : Fin EthLib.Cryptography.Sphincs.Constants.FORS_TREES := ⟨kappa.val,hkappa⟩
  have hselectedCanonical : selected.val = EthLib.Cryptography.Sphincs.msbField
      (ForsDigest.nativeDigest digest) (10*kappa.val) 10 :=
    hselected.trans (ForsDigest.selected_ethlib digest kappa.val hkappa)
  have hfin : (⟨selected.val,hselectedBound⟩ : Fin (2^EthLib.Cryptography.Sphincs.Constants.FORS_HEIGHT)) =
      (EthLib.Cryptography.Sphincs.digestLeaves (ForsDigest.nativeDigest digest))[tree] := by
    apply Fin.ext
    simp only [EthLib.Cryptography.Sphincs.digestLeaves,Fin.getElem_fin,Vector.getElem_ofFn]
    change selected.val = EthLib.Cryptography.Sphincs.msbField (ForsDigest.nativeDigest digest) (10*kappa.val) 10
    exact hselectedCanonical
  have href : EthLib.Cryptography.Sphincs.treeOpen EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
      (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret)) idx tree
      ⟨selected.val,hselectedBound⟩ = ForsSigning.opening seed secret idx digest tree := by
    unfold ForsSigning.opening
    exact congrArg (fun leaf => EthLib.Cryptography.Sphincs.treeOpen EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
      (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret)) idx tree leaf) hfin
  have htree := ForsSigning.constructor_spec treeAddress seed secret idx tree selected s hselectedBound hslen htreeFrame
  rw [href] at htree
  step with htree as ⟨pair,next,nextPath,hconstructed⟩
  rcases pair with ⟨root,chosenSecret⟩
  unfold ForsSigning.TreeResult at hconstructed
  rcases hconstructed with ⟨hroot,hsecret,hpath,hnext⟩
  dsimp only at hroot hsecret hpath hnext
  have hpathLen : nextPath.val.length = 10 := by
    calc
      _ = (nextPath.val.map nativeNode).length := by simp only [List.length_map]
      _ = (ForsSigning.opening seed secret idx digest tree).1.path.toList.length := congrArg List.length hpath
      _ = 10 := Vector.length_toList
  have harray : (to_slice_mut_back nextPath).val = nextPath.val := by
    rw [to_slice_mut_back_post]
    apply Aeneas.Std.Array.from_slice_val
    simpa using hpathLen
  have hpathBytes : ForsSigning.asBytes (Writer.headBytes (to_slice_mut_back nextPath) 10) =
      (ForsSigning.opening seed secret idx digest tree).1.path.flatten.toList :=
    ForsSigning.path_bytes (to_slice_mut_back nextPath) _ (by rw [harray]; exact hpath)
  simp only [alloy_primitives.bits.fixed.FixedBytes.as_slice,lean_sphincs.params.NODE_BYTES]
  step as ⟨head,restoreHead,hhead,hlen,hrestoreHead⟩
  step as ⟨copiedHead,hcopiedHead⟩
  step as ⟨tail,restoreTail,htail,htailLen,hrestoreTail⟩
  have hheadBytes : (restoreHead copiedHead).val =
      (Aeneas.Std.Array.repeat 176#usize 0#u8).val.setSlice! 0 chosenSecret.val := by
    rw [hrestoreHead,hcopiedHead]
    simp only [Aeneas.Std.Array.to_slice,Slice.from_val]
  have htailSize : tail.val.length = 160 := by
    change tail.length = 160
    exact htailLen
  step with Writer.write_nodes_spec (to_slice_mut_back nextPath) tail as ⟨written,hwritten⟩
  have hcount : min 10 (tail.val.length/16) = 10 := by rw [htailSize]; rfl
  have hwrite : written.val = Writer.headBytes (to_slice_mut_back nextPath) 10 := by
    rw [hwritten,hcount]
    have hd : tail.val.drop 160 = [] := List.drop_eq_nil_iff.mpr (by omega)
    simp only [Nat.reduceMul,hd,List.append_nil]
  have hsection : (restoreTail written).val = chosenSecret.val ++ Writer.headBytes (to_slice_mut_back nextPath) 10 := by
    rw [hrestoreTail,hheadBytes,hwrite]
    exact ForsSigning.section_write _ _ _ (by simp) (by simp) (Writer.prefix_length _ 10 (by simp))
  have hsecretBytes : ForsSigning.asBytes chosenSecret.val = (ForsSigning.opening seed secret idx digest tree).1.secret.toList := by
    simpa only [native_node_list,ForsSigning.asBytes] using congrArg Vector.toList hsecret
  refine ⟨hroot,?_⟩
  rw [hsection]
  rw [ForsSigning.asBytes,List.map_append]
  change ForsSigning.asBytes chosenSecret.val ++ ForsSigning.asBytes (Writer.headBytes (to_slice_mut_back nextPath) 10) = _
  rw [hsecretBytes,hpathBytes,EthLib.Cryptography.Sphincs.treeOpeningBytes,Vector.toList_append]

end RustCrypto.ParallelFors

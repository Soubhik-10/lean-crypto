module
public import RustCrypto.Tree.Build.RootBridge
public import RustCrypto.Tree.Cache.Model
public import RustCrypto.Signing.Bytes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.KeyGen
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.TopCache

def derived (secret : Sphincs.SecretKey) : Sphincs.SigningKey :=
  (Sphincs.keygen (m := Id) LeanVM.Semantics.keccakF1600 secret).2

theorem keygen_fields (secret : Sphincs.SecretKey) :
    let S := secret.bytes.toList
    let expanded := Sphincs.shake (m := Id) LeanVM.Semantics.keccakF1600
      (Sphincs.schemeTag ++ List.replicate 6 0 ++ Sphincs.bigEndian 1 Sphincs.keptHeight ++
        Sphincs.address 0 0 Sphincs.AddressType.keys ++ S) 50
    let key := derived secret
    key.seed = S ∧ key.publicSeed = expanded.take 18 ∧ key.prfKey = expanded.drop 18 ∧
      key.keptHeight = 10 ∧ key.kept = BuildRoot.treeLevels key 2 0 10 ∧
      key.surrogates = surrogateBytes key.publicSeed S ∧ key.root = canonicalRoot key ∧
      (Sphincs.keygen (m := Id) LeanVM.Semantics.keccakF1600 secret).1 =
        Sphincs.PublicKey.ofBytes (key.publicSeed ++ key.root) := by
  have hsecrets (P S : Sphincs.Bytes) : Sphincs.secrets (m := Id) LeanVM.Semantics.keccakF1600 P S 8
      (Sphincs.address 2 0 Sphincs.AddressType.surrogate) = surrogateBytes P S := rfl
  have all (P S : Sphincs.Bytes) : ((surrogateBytes P S).zipIdx.take 8) = (surrogateBytes P S).zipIdx :=
    List.take_of_length_le (by rw [List.length_zipIdx, surrogate_count])
  simp only [derived, Sphincs.keygen, Sphincs.keygenBytes, Sphincs.keptHeight, Sphincs.topLayer,
    Sphincs.topHeight, show (10:Nat) < 18 by decide, ite_true, Sphincs.valueBytes, Nat.reduceAdd, Bind.bind, Pure.pure,
    canonicalRoot, BuildRoot.treeLevels, BuildRoot.levelNode, surrogateFold, BuildRoot.mapM_id, Nat.reduceSub, hsecrets, all, and_self]

private theorem pk_bytes (v : Vector UInt8 36) : (Sphincs.PublicKey.ofBytes v.toList).bytes = v := by
  apply Vector.ext
  intro i hi
  simp only [Sphincs.PublicKey.ofBytes, Vector.getElem_ofFn]
  rw [List.getD_eq_getElem _ _ (by simpa only [Vector.length_toList] using hi), Vector.getElem_toList]

@[step] theorem max_tree_height_spec : lean_sphincs.params.MAX_TREE_HEIGHT ⦃ out => out = 18#usize ⦄ := by
  unfold lean_sphincs.params.MAX_TREE_HEIGHT
  step as ⟨h, hh⟩
  have htop : h = 18#u32 := by simpa [lean_sphincs.params.LAYER_HEIGHTS, Aeneas.Std.Array.make] using hh
  rw [htop]
  apply UScalar.eq_of_val_eq
  scalar_tac

/-- Production returns the release public key for every 32-byte seed at kept height ten. -/
theorem key_gen_statement (secret : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.signing.key_gen secret ⦃ out =>
      (native out).toList = (Sphincs.keygen (m := Id) LeanVM.Semantics.keccakF1600
        (SigningBytes.statementSeed secret)).1.bytes.toList ⦄ := by
  let key := derived (SigningBytes.statementSeed secret)
  obtain ⟨hS,hP,_,_,_,_,hrootKey,hpub⟩ := keygen_fields (SigningBytes.statementSeed secret)
  unfold lean_sphincs.signing.key_gen
  step with SigningBytes.expand_key_spec secret as ⟨pk, prf, hpk, hprf⟩
  have hpk' : nativeNode pk = key.publicSeed := hpk.trans hP.symm
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head, restore, hhead, hlen, hrestore⟩
  step as ⟨copied, hcopied⟩
  have hs : (restore copied).val.take 18 = pk.val := by
    rw [hrestore, hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  step with RustCrypto.context_new_spec as ⟨address, ha⟩
  step with RustCrypto.set_tree_spec as ⟨top, ht⟩
  have hf : top.val.take 27 = WotsEthlib.treePrefix pk 2 0 := by
    rw [ht, ha, hs]
    simp [List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append, List.drop_append,
      List.append_assoc, List.take_of_length_le, WotsEthlib.treePrefix, stepWord]
    decide +kernel
  have hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed := by
    rw [hS]
    simp [SigningBytes.statementSeed]
  have hcast : UScalar.cast .U32 10#usize = 10#u32 := by apply UScalar.eq_of_val_eq; simp [UScalar.cast_val_eq]
  simp only [lean_sphincs.params.KEPT_HEIGHT, lift, bind_ok, hcast, Aeneas.Std.Array.to_slice_mut]
  step with BuildRoot.build_xmss_statement key top pk secret 2 0 10#u32 0#u32 _
    (by decide) hpk' hsk hf as ⟨kept, lastAddress, lastPath, hkept, hframe⟩
  step with top_root_statement_spec lastAddress pk kept secret hframe as ⟨root, surrogates, after, hroot, hsurs, ha⟩
  step as ⟨tail, restoreTail, htail, htailLen, hrestoreTail⟩
  have tail_len : tail.length = root.to_slice.length := by rw [htailLen]; simp
  step as ⟨copiedRoot, hcopiedRoot⟩
  have hraw : (restoreTail copiedRoot).val = pk.val ++ root.val := by
    rw [hrestoreTail, hcopiedRoot, hrestore, hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  have he : (native root).toList = key.root := by
    rw [hrootKey]
    simpa only [hpk', native_list, hsk, hkept, canonicalRoot] using hroot
  have hbytes : (native (restoreTail copiedRoot)).toList = key.publicSeed ++ key.root := by
    rw [native_list, hraw, List.map_append]
    exact congrArg₂ List.append hpk' he
  rw [hpub, ← hbytes, pk_bytes]

end RustCrypto.KeyGen

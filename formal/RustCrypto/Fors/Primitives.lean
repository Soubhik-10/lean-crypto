module
public import RustCrypto.Fors.Forest.Prefix
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge

abbrev instanceHead (seed : Node) (idx : Nat) (tag : Nat) :=
  typedKeyHead seed 0 (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 tag 0 0

def instanceFrame (address : Address) (seed : Node) (idx : Nat) : Prop :=
  address.val.take 27 = (instanceHead seed idx Sphincs.AddressType.forsTree).take 27

theorem domain_header (address : Address) (seed : Node) (idx : Nat)
    (tag : Nat) (h : instanceFrame address seed idx) :
    (WotsSource.domain address (stepWord tag) (stepWord (Sphincs.position idx 0).2)).val.take 40 =
      instanceHead seed idx tag := by
  unfold instanceFrame at h
  rw [domain_head, h]
  simp [instanceHead, typedKeyHead, headBytes, List.take_append, List.take_of_length_le, List.append_assoc]
  rw [show stepWord 0 = 0#u32 by rfl, zero_word_bytes]
  rfl

theorem instance_frame (address : Address) (seed : Node) (idx : Nat)
    (tag : Nat) (h : address.val.take 40 = instanceHead seed idx tag) :
    instanceFrame address seed idx := by
  have hp := congrArg (List.take 27) h
  simp only [List.take_take] at hp
  refine hp.trans ?_
  simp [instanceHead, typedKeyHead, headBytes, List.take_append, List.take_of_length_le, List.append_assoc]

abbrev canonicalRecover (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat) :=
  Sphincs.forsPublicKeyFromSignature (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
    (Sphincs.position idx 0).1 (Sphincs.position idx 0).2
    (Implementation.digestFields (native digest).toList).2 (nativeBytes (bytes.take 3168))

set_option maxHeartbeats 600000 in
private theorem canonical_recover (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (idx : Nat) (hroom : 3168 ≤ bytes.length) :
    canonicalRecover bytes digest seed idx =
      Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (Sphincs.address 0 (Sphincs.position idx 0).1 Sphincs.AddressType.forsRoots (Sphincs.position idx 0).2)
        (rootsBefore bytes digest seed idx 16) := by
  let indices := (Implementation.digestFields (native digest).toList).2
  let openings := Sphincs.chunks (nativeBytes (bytes.take 3168)) 198
  have hi : indices.length = 16 := by simp [indices, Implementation.digestFields, Sphincs.forsTreeCount]
  have ho : openings.length = 16 := by simp [openings, Sphincs.chunks, nativeBytes, Nat.min_eq_left hroom]
  let recover := fun (entry : (Nat × Sphincs.Bytes) × Nat) =>
    ForsBatch.recoverOpening (nativeNode seed) idx entry.2 entry.1.1 entry.1.2
  have hrows : (recoveredRoots bytes digest seed idx).toList.length = 16 := Vector.length_toList
  have hr : ((indices.zip openings).zipIdx.map recover) = (recoveredRoots bytes digest seed idx).toList := by
    apply List.ext_getElem
    · simp [hi, ho, hrows]
    · intro i hleft hright
      have h : i < 16 := by simpa only [hrows] using hright
      have hopen : openings[i]'(by omega) = (native (openingAt bytes (198*i))).toList := by
        simp only [openings, Sphincs.chunks, List.getElem_map, List.getElem_range, nativeBytes,
          ← List.map_drop, ← List.map_take, List.drop_take, List.take_take, native_list,
          openingAt_val bytes (198*i) (by omega), show min 198 (3168 - 198*i) = 198 by omega]
      simp only [List.getElem_map, List.getElem_zipIdx, List.getElem_zip, Nat.zero_add, recover,
        recoveredRoots, Vector.getElem_toList]
      change _ = (Vector.ofFn (recovered bytes digest seed idx) : Vector _ 16)[i]'h
      rw [Vector.getElem_ofFn, recovered]
      rw [hopen]
      change _ = ForsBatch.recoverOpening _ _ _ (indices[i]!) _
      rw [getElem!_pos indices i (by omega)]
  have hp : rootsBefore bytes digest seed idx 16 = (recoveredRoots bytes digest seed idx).toList.flatten := by
    unfold rootsBefore
    rw [List.take_of_length_le (by omega), List.flatMap_id]
  unfold canonicalRecover Sphincs.forsPublicKeyFromSignature
  change Sphincs.tweakableHash _ _ _ (Id.run ((indices.zip openings).zipIdx.mapM (m := Id) recover)).flatten = _
  rw [List.idRun_mapM]
  change Sphincs.tweakableHash _ _ _ ((indices.zip openings).zipIdx.map recover).flatten = _
  rw [hr, hp]

theorem instance_of_forsFrame {address : Address} {seed : Node} {idx : Nat}
    (h : ForsBatch.forsFrame address seed idx) : instanceFrame address seed idx := by
  unfold ForsBatch.forsFrame at h
  unfold instanceFrame
  simpa only [List.take_take, show min 27 32 = 27 by decide] using congrArg (List.take 27) h

/-- The translated verifier consumes 3,168 FORS bytes and compresses 16 release roots in order. -/
theorem recover_fors_of_trees (address : Address) (reader : Slice U8)
    (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat)
    (hroom : 3168 ≤ reader.val.length) (hframe : instanceFrame address seed idx)
    (trees : ∀ (a : Address) (roots : List U8), ForsBatch.forsFrame a seed idx →
      lean_sphincs.fors.recover_trees a reader digest roots ⦃ out =>
        out.1 = some () ∧ ForsBatch.forsFrame out.2.1 seed idx ∧ out.2.2.1.val = reader.val.drop 3168 ∧
        nativeBytes out.2.2.2 = nativeBytes roots ++ rootsBefore reader.val digest seed idx 16 ⦄) :
    lean_sphincs.fors.recover_fors address reader digest
      (stepWord (Sphincs.position idx 0).2) ⦃ out =>
      out.1.map nativeNode = some (canonicalRecover reader.val digest seed idx) ∧
      instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 3168 ⦄ := by
  unfold lean_sphincs.fors.recover_fors
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY, lean_sphincs.fors.FORS_TREE]
  let pair := stepWord (Sphincs.position idx 0).2
  step with WotsSource.domain_spec address 4#u32 pair as ⟨publicAddress,hpublic⟩
  have hp : publicAddress.val.take 40 = instanceHead seed idx Sphincs.AddressType.forsRoots := by
    rw [hpublic]
    exact domain_header address seed idx Sphincs.AddressType.forsRoots hframe
  step with accumulator_spec publicAddress as ⟨roots,hroots⟩
  step with WotsSource.domain_spec publicAddress 3#u32 pair as ⟨treeAddress,htree⟩
  have ht : treeAddress.val.take 40 = instanceHead seed idx Sphincs.AddressType.forsTree := by
    rw [htree]
    exact domain_header publicAddress seed idx Sphincs.AddressType.forsTree (instance_frame publicAddress seed idx Sphincs.AddressType.forsRoots hp)
  have htreeFrame : ForsBatch.forsFrame treeAddress seed idx := by
    simpa only [ForsBatch.forsFrame, instanceHead, List.take_take, show min 32 40 = 32 by decide] using congrArg (List.take 32) ht
  step with trees treeAddress roots htreeFrame
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnext,hremaining,hrootBytes⟩
  rw [hstatus]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec (RustCrypto.digest nextRoots) as ⟨root,hroot⟩
  refine ⟨?_,instance_of_forsFrame hnext,hremaining⟩
  change some (nativeNode root) = some (canonicalRecover reader.val digest seed idx)
  apply congrArg some
  rw [canonical_recover _ _ _ _ hroom, nativeNode, native_list, hroot, truncated_digest]
  rw [hroots, hp] at hrootBytes
  change (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 (nativeBytes nextRoots)).take 18 = _
  rw [hrootBytes]
  simp only [nativeBytes, instanceHead, key_head_native]
  rfl

/-- The verifier rejects every truncated forest, consuming exactly its complete batches. -/
theorem recover_fors_of_short_trees (address : Address) (reader : Slice U8)
    (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat)
    (consumed : Nat) (hframe : instanceFrame address seed idx)
    (trees : ∀ (a : Address) (roots : List U8), ForsBatch.forsFrame a seed idx →
      lean_sphincs.fors.recover_trees a reader digest roots ⦃ out =>
        out.1 = none ∧ ForsBatch.forsFrame out.2.1 seed idx ∧ out.2.2.1.val = reader.val.drop consumed ⦄) :
    lean_sphincs.fors.recover_fors address reader digest
      (stepWord (Sphincs.position idx 0).2) ⦃ out =>
      out.1 = none ∧ instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop consumed ⦄ := by
  unfold lean_sphincs.fors.recover_fors
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY, lean_sphincs.fors.FORS_TREE]
  let pair := stepWord (Sphincs.position idx 0).2
  step with WotsSource.domain_spec address 4#u32 pair as ⟨publicAddress,hpublic⟩
  have hp : publicAddress.val.take 40 = instanceHead seed idx Sphincs.AddressType.forsRoots := by
    rw [hpublic]
    exact domain_header address seed idx Sphincs.AddressType.forsRoots hframe
  step with accumulator_spec publicAddress as ⟨roots,hroots⟩
  step with WotsSource.domain_spec publicAddress 3#u32 pair as ⟨treeAddress,htree⟩
  have ht : treeAddress.val.take 40 = instanceHead seed idx Sphincs.AddressType.forsTree := by
    rw [htree]
    exact domain_header publicAddress seed idx Sphincs.AddressType.forsTree (instance_frame publicAddress seed idx Sphincs.AddressType.forsRoots hp)
  have htreeFrame : ForsBatch.forsFrame treeAddress seed idx := by
    simpa only [ForsBatch.forsFrame, instanceHead, List.take_take, show min 32 40 = 32 by decide] using congrArg (List.take 32) ht
  step with trees treeAddress roots htreeFrame
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnext,hremaining⟩
  rw [hstatus]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok, WP.spec_ok]
  exact ⟨True.intro,instance_of_forsFrame hnext,hremaining⟩

end RustCrypto.ForsForest

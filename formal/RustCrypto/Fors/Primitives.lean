module
public import RustCrypto.Fors.Forest.Prefix
public import RustCrypto.Fors.OpeningBytes
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge

abbrev instanceHead (seed : Node) (idx : Sphincs.Index) (tag : Sphincs.AddressType) :=
  typedKeyHead seed 0 (Sphincs.treeOfIndex 0 idx) (Sphincs.leafOfIndex 0 idx) tag 0 0

def instanceFrame (address : Address) (seed : Node) (idx : Sphincs.Index) : Prop :=
  address.val.take 27 = (instanceHead seed idx .forsTree).take 27

theorem domain_header (address : Address) (seed : Node) (idx : Sphincs.Index)
    (tag : Sphincs.AddressType) (h : instanceFrame address seed idx) :
    (WotsSource.domain address (stepWord tag.word) (stepWord (Sphincs.leafOfIndex 0 idx).val)).val.take 40 =
      instanceHead seed idx tag := by
  unfold instanceFrame at h
  rw [domain_head, h]
  simp [instanceHead, typedKeyHead, headBytes, List.take_append, List.take_of_length_le, List.append_assoc]
  rw [show stepWord 0 = 0#u32 by rfl, zero_word_bytes]
  rfl

theorem instance_frame (address : Address) (seed : Node) (idx : Sphincs.Index)
    (tag : Sphincs.AddressType) (h : address.val.take 40 = instanceHead seed idx tag) :
    instanceFrame address seed idx := by
  have hp := congrArg (List.take 27) h
  simp only [List.take_take] at hp
  refine hp.trans ?_
  simp [instanceHead, typedKeyHead, headBytes, List.take_append, List.take_of_length_le, List.append_assoc]

abbrev canonicalRecover (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) :=
  Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx
    (Sphincs.digestForsLeaves digest)
    (fun tree => Sphincs.ForsTreeOpening.ofBytes (native (openingAt bytes (198*tree.val))).toList)

private theorem canonical_recover (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) :
    canonicalRecover bytes digest seed idx =
      Sphincs.Verification.forsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx
        (recovered bytes digest seed idx) := by
  unfold canonicalRecover Sphincs.Verification.forsRecover
  simp only [Implementation.sequenceFin_id, Bind.bind]
  apply congrArg (Sphincs.Verification.forsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx)
  funext t
  unfold recovered
  rw [ForsBatch.nativeOpening_eq]

private theorem roots_full (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) :
    rootsBefore bytes digest seed idx 28 = Sphincs.digestsPayload (recovered bytes digest seed idx) := by
  have hl : (recoveredRoots bytes digest seed idx).toList.length ≤ 28 := by simp; decide
  rw [rootsBefore, List.take_of_length_le hl]
  simp only [recoveredRoots, Vector.toList_ofFn, Sphincs.digestsPayload]
  rfl

theorem instance_of_forsFrame {address : Address} {seed : Node} {idx : Sphincs.Index}
    (h : ForsBatch.forsFrame address seed idx) : instanceFrame address seed idx := by
  unfold ForsBatch.forsFrame at h
  unfold instanceFrame
  simpa only [List.take_take, show min 27 32 = 27 by decide] using congrArg (List.take 27) h

/-- The translated verifier consumes 5,544 FORS bytes and compresses 28 release roots in order. -/
theorem recover_fors_of_trees (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hframe : instanceFrame address seed idx)
    (trees : ∀ (a : Address) (roots : List U8), ForsBatch.forsFrame a seed idx →
      lean_sphincs.fors.recover_trees a reader (ForsDigest.digestBytes digest) roots ⦃ out =>
        out.1 = some () ∧ ForsBatch.forsFrame out.2.1 seed idx ∧ out.2.2.1.val = reader.val.drop 5544 ∧
        nativeBytes out.2.2.2 = nativeBytes roots ++ rootsBefore reader.val digest seed idx 28 ⦄) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1.map nativeNode = some (canonicalRecover reader.val digest seed idx) ∧
      instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 5544 ⦄ := by
  unfold lean_sphincs.fors.recover_fors
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY, lean_sphincs.fors.FORS_TREE]
  let pair := stepWord (Sphincs.leafOfIndex 0 idx).val
  step with WotsSource.domain_spec address 4#u32 pair as ⟨publicAddress,hpublic⟩
  have hp : publicAddress.val.take 40 = instanceHead seed idx .forsRoots := by
    rw [hpublic]
    exact domain_header address seed idx .forsRoots hframe
  step with accumulator_spec publicAddress as ⟨roots,hroots⟩
  step with WotsSource.domain_spec publicAddress 3#u32 pair as ⟨treeAddress,htree⟩
  have ht : treeAddress.val.take 40 = instanceHead seed idx .forsTree := by
    rw [htree]
    exact domain_header publicAddress seed idx .forsTree (instance_frame publicAddress seed idx .forsRoots hp)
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
  rw [canonical_recover]
  change HashSig.ofLittleEndianBytes 18 (native root).toList = _
  rw [native_list, hroot, truncated_digest]
  have hb : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
  rw [hroots, hp, roots_full] at hrootBytes
  change Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600
    (nativeBytes nextRoots)) = _
  rw [hrootBytes]
  change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600
    (Sphincs.addressedHashInput (nativeNode seed) (Sphincs.forsAddress .forsRoots idx 0 0)
      (Sphincs.digestsPayload (recovered reader.val digest seed idx))))
  simp only [nativeBytes, instanceHead, key_head_native, Sphincs.addressedHashInput, hb]
  rfl

/-- The verifier rejects every truncated forest, consuming exactly its complete batches. -/
theorem recover_fors_of_short_trees (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (consumed : Nat) (hframe : instanceFrame address seed idx)
    (trees : ∀ (a : Address) (roots : List U8), ForsBatch.forsFrame a seed idx →
      lean_sphincs.fors.recover_trees a reader (ForsDigest.digestBytes digest) roots ⦃ out =>
        out.1 = none ∧ ForsBatch.forsFrame out.2.1 seed idx ∧ out.2.2.1.val = reader.val.drop consumed ⦄) :
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1 = none ∧ instanceFrame out.2.1 seed idx ∧
      out.2.2.val = reader.val.drop consumed ⦄ := by
  unfold lean_sphincs.fors.recover_fors
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY, lean_sphincs.fors.FORS_TREE]
  let pair := stepWord (Sphincs.leafOfIndex 0 idx).val
  step with WotsSource.domain_spec address 4#u32 pair as ⟨publicAddress,hpublic⟩
  have hp : publicAddress.val.take 40 = instanceHead seed idx .forsRoots := by
    rw [hpublic]
    exact domain_header address seed idx .forsRoots hframe
  step with accumulator_spec publicAddress as ⟨roots,hroots⟩
  step with WotsSource.domain_spec publicAddress 3#u32 pair as ⟨treeAddress,htree⟩
  have ht : treeAddress.val.take 40 = instanceHead seed idx .forsTree := by
    rw [htree]
    exact domain_header publicAddress seed idx .forsTree (instance_frame publicAddress seed idx .forsRoots hp)
  have htreeFrame : ForsBatch.forsFrame treeAddress seed idx := by
    simpa only [ForsBatch.forsFrame, instanceHead, List.take_take, show min 32 40 = 32 by decide] using congrArg (List.take 32) ht
  step with trees treeAddress roots htreeFrame
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnext,hremaining⟩
  rw [hstatus]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, bind_ok, WP.spec_ok]
  exact ⟨True.intro,instance_of_forsFrame hnext,hremaining⟩

end RustCrypto.ForsForest
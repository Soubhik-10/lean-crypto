module
public import RustCrypto.Fors.Forest.Loop
public import RustCrypto.Fors.OpeningBytes
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.ClimbBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem recover_trees_spec (address : Address) (reader : Slice U8) (roots : List U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : 5544 ≤ reader.val.length)
    (hframe : ForsBatch.forsFrame address seed idx) :
    lean_sphincs.fors.recover_trees address reader (ForsDigest.digestBytes digest) roots ⦃ out =>
      out.1 = some () ∧ out.2.1 = address ∧ out.2.2.1.val = reader.val.drop 5544 ∧
      nativeBytes out.2.2.2 = nativeBytes roots ++ rootsBefore reader.val digest seed idx 28 ⦄ := by
  unfold lean_sphincs.fors.recover_trees
  step with clone_array_spec address as ⟨addresses,haddresses⟩
  have hframes : ∀ j : Fin width, ForsBatch.forsFrame (addresses[j.val]!) seed idx := by
    intro j
    rw [haddresses j.val j.isLt]
    exact hframe
  step with forest_loop_spec reader roots addresses digest seed idx hreader hframes
    as ⟨status,remaining,nextRoots,hstatus,hremaining,hroots⟩
  exact ⟨hstatus,hremaining,hroots⟩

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

/-- The translated verifier consumes 5,544 FORS bytes and compresses 28 release roots in order. -/
@[step] theorem recover_fors_statement_spec (address : Address) (reader : Slice U8)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index)
    (hreader : 5544 ≤ reader.val.length) (hframe : instanceFrame address seed idx) :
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
  step with recover_trees_spec treeAddress reader roots digest seed idx hreader htreeFrame
    as ⟨status,nextAddress,remaining,nextRoots,hstatus,hnext,hremaining,hrootBytes⟩
  rw [hstatus]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec (RustCrypto.digest nextRoots) as ⟨root,hroot⟩
  refine ⟨?_,hnext ▸ instance_frame treeAddress seed idx .forsTree ht,hremaining⟩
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

end RustCrypto.ForsForest
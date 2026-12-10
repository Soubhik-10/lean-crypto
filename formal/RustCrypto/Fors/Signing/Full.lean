module
public import RustCrypto.Fors.Signing.Loop
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.ForsPrimitives
open Sphincs.KeyGenerationAndSigning (ExpandedKey forsOpen)
set_option maxRecDepth 4096

abbrev canonicalSign (key : ExpandedKey) (idx : Sphincs.Index) (digest : Sphincs.MessageDigest) :=
  forsOpen (m := Id) LeanVM.Semantics.keccakF1600 key idx (Sphincs.digestForsLeaves digest)

private theorem canonical (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :
    canonicalSign key idx d =
      (Sphincs.Verification.forsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed idx
        (fun t => (reference key idx d t).1), fun t => (reference key idx d t).2) := by
  unfold canonicalSign forsOpen
  simp only [Implementation.sequenceFin_id,Bind.bind,Pure.pure,reference]

theorem encoded_length (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :
    (List.ofFn (fun t => ((canonicalSign key idx d).2 t).toBytes)).flatten.length = 5544 := by
  rw [canonical, ← encoded_full]
  exact OrderedPrefix.prefix_length (rows key idx d) (fun row => row.2.toBytes) 198
    (fun row => opening_length row.2) 28 (by decide)

private theorem instance_iff (a : Address) (seed : Node) (idx : Sphincs.Index) :
    ForsForest.instanceFrame a seed idx ↔ frame a seed idx := by
  unfold frame ForsForest.instanceFrame
  simp [ForsForest.instanceHead, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
    List.append_assoc]

/-- The production signer emits the statement's 28 openings and compresses all roots in order. -/
theorem sign_statement (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest)
    (a : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (out : Slice U8)
    (hlen : 5544 ≤ out.val.length) (hf : frame a seed idx) (hpk : nativeNode seed = key.publicSeed)
    (hsk : asBytes secret.val = key.secretSeed.bytes.toList) :
    lean_sphincs.fors.sign a secret (ForsDigest.digestBytes d) (stepWord (Sphincs.leafOfIndex 0 idx).val) out ⦃ res =>
      nativeNode res.1 = (canonicalSign key idx d).1 ∧ frame res.2.1 seed idx ∧
      asBytes res.2.2.val = (List.ofFn (fun t => ((canonicalSign key idx d).2 t).toBytes)).flatten ++
        (asBytes out.val).drop 5544 ⦄ := by
  rw [canonical]
  unfold lean_sphincs.fors.sign
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY]
  let pair := stepWord (Sphincs.leafOfIndex 0 idx).val
  step with WotsSource.domain_spec a 4#u32 pair as ⟨scopedAddress,hs⟩
  have hp : scopedAddress.val.take 40 = ForsForest.instanceHead seed idx .forsRoots := by
    rw [hs]
    exact ForsForest.domain_header a seed idx .forsRoots ((instance_iff ..).mpr hf)
  have hf' := (instance_iff ..).mp (ForsForest.instance_frame scopedAddress seed idx .forsRoots hp)
  step with accumulator_spec scopedAddress as ⟨roots,hr⟩
  step with loop_spec key idx d scopedAddress seed secret out roots hlen hf' hpk hsk as ⟨next,buffer,hashed,hnext,hbytes,hinput⟩
  simp only [alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec (RustCrypto.digest hashed) as ⟨root,hroot⟩
  refine ⟨?_,hnext,?_⟩
  · change HashSig.ofLittleEndianBytes 18 (native root).toList = _
    rw [native_list,hroot,truncated_digest]
    have hb : HashSig.littleEndianBytes 18 (nativeNode seed) = (native seed).toList := asBits_bytes seed
    rw [hr,hp,roots_full] at hinput
    change Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 (asBytes hashed)) = _
    rw [hinput]
    change _ = Sphincs.truncateHash (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600
      (Sphincs.addressedHashInput key.publicSeed (Sphincs.forsAddress .forsRoots idx 0 0)
        (Sphincs.digestsPayload (fun t => (reference key idx d t).1))))
    simp only [asBytes, ForsForest.instanceHead, key_head_native, Sphincs.addressedHashInput, ← hpk, hb]
    rfl
  · rw [hbytes, encoded_full]

end RustCrypto.ForsSigning

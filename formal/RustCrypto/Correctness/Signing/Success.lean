module
public import RustCrypto.Correctness.Signing.Core
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs Sphincs.Verification Sphincs.KeyGenerationAndSigning
local notation "π" => LeanVM.Semantics.keccakF1600

attribute [local irreducible] verifyFields verifyLayers messageDigest forsRecover keygenInternal treeLevels expandKey

private theorem generated_key (secret : SecretKey) :
    keygen (m := Id) π secret = (keygenInternal (m := Id) π (expandKey (m := Id) π secret)).1.toPublicKey := by
  unfold keygen
  simp only [Bind.bind, Pure.pure]
  generalize keygenInternal (m := Id) π (expandKey (m := Id) π secret) = k
  cases k
  rfl

private theorem verify_success (perm : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState) (pk : PublicKeyFields) (msg : HashSig.Message) (fields : SignatureFields)
    (d : MessageDigest) (x : Digest) (hd : messageDigest (m := Id) perm pk fields.randomizer msg = d)
    (hf : forsRecover (m := Id) perm pk.publicSeed (digestIndex d) (digestForsLeaves d) fields.forsOpening = x)
    (hl : verifyLayers (m := Id) perm pk.publicSeed (digestIndex d) fields layerCount x = some pk.root) :
    verify (m := Id) perm pk.toPublicKey msg fields.toSignature = true := by
  rw [verify_toPublicKey, fields.toSignature_fields]
  simp only [verifyFields, Bind.bind, Pure.pure, hd, hf, hl, decide_true]

private theorem top_root (key : ExpandedKey) (idx : Index) :
    FullSign.rootValue key idx 2 = (keygenInternal (m := Id) π key).1.root := by
  change levelNode (treeLevels (m := Id) π key topLayer (treeOfIndex topLayer idx)) (layerHeight topLayer) 0 = _
  rw [top_tree_zero]
  unfold keygenInternal
  rfl

private theorem stages_success (key : ExpandedKey) (idx : Index) (limit : Nat) (node rho : Digest)
    (opening : ForsTreeIndex → ForsTreeOpening) (written : List UInt8)
    (h : FullSign.runStages key idx limit FullSign.stages node (HashSig.littleEndianBytes 18 rho ++
      (List.ofFn fun t => (opening t).toBytes).flatten) = .ok written) :
    ∃ fields : SignatureFields, written = fields.toBytes ∧ fields.randomizer = rho ∧ fields.forsOpening = opening ∧
      verifyLayers (m := Id) π key.publicSeed idx fields layerCount node = some (FullSign.rootValue key idx 2) := by
  let start := HashSig.littleEndianBytes 18 rho ++ (List.ofFn fun t => (opening t).toBytes).flatten
  let attempt := fun (l : Layer) msg => otsSignFrom (m := Id) π key l (treeOfIndex l idx) (leafOfIndex l idx) msg limit 0
  change FullSign.runStages key idx limit [0,1,2] node start = .ok written at h
  simp only [FullSign.runStages] at h
  cases hb : attempt 0 node with
  | none => dsimp only [attempt] at hb; rw [hb] at h; contradiction
  | some b =>
    rcases b with ⟨bc,bv⟩
    dsimp only [attempt] at hb
    simp only [hb] at h
    cases hm : attempt 1 (FullSign.rootValue key idx 0) with
    | none => dsimp only [attempt] at hm; rw [hm] at h; contradiction
    | some m =>
      rcases m with ⟨mc,mv⟩
      dsimp only [attempt] at hm
      simp only [hm] at h
      cases ht : attempt 2 (FullSign.rootValue key idx 1) with
      | none => dsimp only [attempt] at ht; rw [ht] at h; contradiction
      | some t =>
        rcases t with ⟨tc,tv⟩
        dsimp only [attempt] at ht
        simp only [ht] at h
        let b := FullSign.layerSignature key idx 0 bc bv
        let m := FullSign.layerSignature key idx 1 mc mv
        let t := FullSign.layerSignature key idx 2 tc tv
        let fields : SignatureFields := ⟨rho,opening,layerSignatures b m t⟩
        refine ⟨fields, ?_,rfl,rfl,?_⟩
        · rw [signature_fields_bytes]
          exact (Except.ok.inj h).symm
        · have h0 := layer_signature_root key idx 0 node limit bc bv fields hb rfl
          have h1 := layer_signature_root key idx 1 (FullSign.rootValue key idx 0) limit mc mv fields hm rfl
          have h2 := layer_signature_root key idx 2 (FullSign.rootValue key idx 1) limit tc tv fields ht rfl
          rw [WholeVerifier.three_layers,h0,Option.bind_some,h1,Option.bind_some,h2]

private theorem signed_fields (key : ExpandedKey) (message : HashSig.Message) (limit : Nat) (written : List UInt8)
    (h : FullSign.signFromKey key message limit = .ok written) :
    ∃ fields : SignatureFields, written = fields.toBytes ∧
      verify (m := Id) π (keygenInternal (m := Id) π key).1.toPublicKey message fields.toSignature = true := by
  let pk := (keygenInternal (m := Id) π key).1
  let rho := prfMessage (m := Id) π key.secretPrfKey key.publicSeed message
  let d := messageDigest (m := Id) π pk rho message
  let idx := digestIndex d
  let opening := forsOpen (m := Id) π key idx (digestForsLeaves d)
  obtain ⟨f,hw,hr,ho,hl⟩ := stages_success key idx limit opening.1 rho opening.2 written h
  refine ⟨f,hw,?_⟩
  have hp : pk.publicSeed = key.publicSeed := by unfold pk keygenInternal; rfl
  apply verify_success π pk message f d opening.1
  · rw [hr]
  · rw [hp,ho]
    exact fors_recover_sign key idx (digestForsLeaves d)
  · rw [hp,hl,top_root]

private theorem run_true (x : Id Bool) (h : x = true) : Id.run x = true := h

private theorem verified_bytes (pk packed : PublicKey) (msg : HashSig.Message) (sig : Signature)
    (hp : pk = packed) (hv : verify (m := Id) π packed msg sig = true) : verifyWithKeccak pk msg sig = true := by
  subst packed
  exact run_true (verify (m := Id) π pk msg sig) hv

/-- A bounded signing success emits the canonical bytes of a signature accepted by the release verifier. -/
theorem native_sign_success (secret : SecretKey) (message : HashSig.Message) (limit : Nat) (written : List UInt8)
    (h : FullSign.signBounded secret message limit = .ok written) :
    ∃ sig : Signature, written = sig.bytes.toList ∧ verifyWithKeccak (keygen (m := Id) π secret) message sig = true := by
  obtain ⟨f,hw,hv⟩ := signed_fields (expandKey (m := Id) π secret) message limit written h
  refine ⟨f.toSignature,hw.trans f.toSignature_bytes.symm,?_⟩
  exact verified_bytes _ _ message f.toSignature (generated_key secret) hv
end RustCrypto.CanonicalCorrectness

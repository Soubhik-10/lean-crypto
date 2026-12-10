module
public import RustCrypto.Signing.Full.Public
public import RustCrypto.Signing.Full.Native
public import Sphincs.Codec
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.AddressBridge Sphincs.KeyGenerationAndSigning
set_option maxRecDepth 4096

private theorem pack_layers (rho : Sphincs.Digest) (opening : Sphincs.Digest × (Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening))
    (bottom : Sphincs.Digest → Option (Sphincs.LayerSignature 0 × Sphincs.Digest))
    (middle : Sphincs.Digest → Option (Sphincs.LayerSignature 1 × Sphincs.Digest))
    (top : Sphincs.Digest → Option (Sphincs.LayerSignature 2 × Sphincs.Digest)) :
    ((do let (b,r) ← bottom opening.1; let (m,s) ← middle r; let (t,_) ← top s; pure (layerSignatures b m t)) : Option _).map
      (fun layers => HashSig.littleEndianBytes 18 rho ++
        (List.ofFn fun i => (opening.2 i).toBytes).flatten ++ (List.ofFn fun i => (layers i).toBytes).flatten) =
    (match opening with
    | (node,trees) => match bottom node with
      | some (b,r) => match middle r with
        | some (m,s) => match top s with
          | some (t,_) => some (Sphincs.SignatureFields.mk rho trees (layerSignatures b m t))
          | _ => none
        | _ => none
      | _ => none).map
      (fun (sig : Sphincs.SignatureFields) => sig.toSignature.bytes.toList) := by
  obtain ⟨node,trees⟩ := opening
  dsimp only
  cases hb : bottom node with
  | none => rfl
  | some b =>
    cases hm : middle b.2 with
    | none => simp [hm]
    | some m =>
      cases ht : top m.2 with
      | none => simp [hm,ht]
      | some t => simp [hm,ht,Sphincs.SignatureFields.toSignature_bytes,Sphincs.SignatureFields.toBytes]

attribute [local irreducible] signLayer treeLevels levelNode prfMessage Sphincs.Verification.messageDigest Sphincs.digestIndex
  Sphincs.digestForsLeaves forsOpen Sphincs.SignatureFields.toSignature
private theorem release_bytes (π : LeanVM.Semantics.KeccakState → LeanVM.Semantics.KeccakState)
    (key : ExpandedKey) (message : HashSig.Message) :
    let pk := keygenInternal (m := Id) π key
    let rho := prfMessage (m := Id) π key.secretPrfKey key.publicSeed message
    let d := Sphincs.Verification.messageDigest (m := Id) π pk.1 rho message
    let idx := Sphincs.digestIndex d
    let opening := forsOpen (m := Id) π key idx (Sphincs.digestForsLeaves d)
    let layers : Option ((l : Sphincs.Layer) → Sphincs.LayerSignature l) := do
      let (b,r) ← signLayer (m := Id) π key pk.2 idx 0 opening.1
      let (m,s) ← signLayer (m := Id) π key pk.2 idx 1 r
      let (t,_) ← signLayer (m := Id) π key pk.2 idx 2 s
      pure (layerSignatures b m t)
    layers.map (fun sig => HashSig.littleEndianBytes 18 rho ++ (List.ofFn fun i => (opening.2 i).toBytes).flatten ++
      (List.ofFn fun l => (sig l).toBytes).flatten) =
      (signWithExpandedKey (m := Id) π key message).map (fun f => f.toSignature.bytes.toList) := by
  unfold signWithExpandedKey
  simp only [Bind.bind,Pure.pure]
  cases hk : keygenInternal (m := Id) π key with
  | mk pk levels =>
    exact pack_layers _ _ (signLayer (m := Id) π key levels _ 0) (signLayer (m := Id) π key levels _ 1)
      (signLayer (m := Id) π key levels _ 2)

private theorem default_release (key : ExpandedKey) (message : HashSig.Message) :
    (signFromKey key message Sphincs.encodingAttemptLimit).toOption =
      (signWithExpandedKey (m := Id) LeanVM.Semantics.keccakF1600 key message).map
        (fun (sig : Sphincs.SignatureFields) => sig.toSignature.bytes.toList) := by
  let π := LeanVM.Semantics.keccakF1600
  let rho : Sphincs.Digest := prfMessage (m := Id) π key.secretPrfKey key.publicSeed message
  let d : Sphincs.MessageDigest := Sphincs.Verification.messageDigest (m := Id) π (keygenInternal (m := Id) π key).1 rho message
  let idx := Sphincs.digestIndex d
  let opening : Sphincs.Digest × (Sphincs.ForsTreeIndex → Sphincs.ForsTreeOpening) := forsOpen (m := Id) π key idx (Sphincs.digestForsLeaves d)
  have h := runStages_release key idx opening.1 (HashSig.littleEndianBytes 18 rho ++ (List.ofFn fun i => (opening.2 i).toBytes).flatten)
  exact h.trans (release_bytes π key message)

@[step] theorem sign_statement (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.sign secret message ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message)
        Sphincs.encodingAttemptLimit ⦄ := by
  unfold lean_sphincs.signing.sign
  step with counter_limit_spec as ⟨limit,hl⟩
  step with sign_with_limit_statement secret message limit as ⟨result,hr⟩
  have hh : limit.val = Sphincs.encodingAttemptLimit := hl.trans (by norm_num [Sphincs.encodingAttemptLimit])
  exact hh ▸ hr

private theorem pack_option (s : Option Sphincs.SignatureFields) :
    s.map (fun f => f.toSignature.bytes.toList) = (s.map Sphincs.SignatureFields.toSignature).map (fun sig => sig.bytes.toList) := by
  cases s <;> rfl

attribute [local irreducible] signWithExpandedKey expandKey signFromKey
theorem sign_release (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) :
    lean_sphincs.signing.sign secret message ⦃ out =>
      (nativeResult out).toOption = (sign (m := Id) LeanVM.Semantics.keccakF1600 (SigningBytes.statementSeed secret)
        (MessageHashBridge.asMessage message)).map (fun sig => sig.bytes.toList) ⦄ := by
  apply WP.spec_mono (sign_statement secret message)
  intro out hout
  rw [hout]
  have h := default_release (expandKey (m := Id) LeanVM.Semantics.keccakF1600 (SigningBytes.statementSeed secret))
    (MessageHashBridge.asMessage message)
  exact h.trans (pack_option _)

end RustCrypto.FullSign

module
public import RustCrypto.Correctness.Signing.Core
public import RustCrypto.Correctness.Signing.Inputs
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs
local notation "π" => LeanVM.Semantics.keccakF1600

attribute [local irreducible] Sphincs.verifyLayer Sphincs.forsPublicKeyFromSignature Sphincs.messageDigest
  Sphincs.forsSign Sphincs.randomizer FullSign.layerWithLimit KeyGen.derived

private theorem verify_fields (key : SigningKey) (msg rho f a b c n n0 n1 : Bytes) (idx : Nat) (indices : List Nat)
    (hP : key.publicSeed.length = 18) (hroot : key.root.length = 18) (hm : msg.length = 36)
    (hr : rho.length = 18) (hf : f.length = 3168) (ha : a.length = 742) (hb : b.length = 742) (hc : c.length = 976)
    (hd : messageDigest (m := Id) π rho key.publicSeed key.root msg = (idx,indices))
    (hoff : forsPublicKeyFromSignature (m := Id) π key.publicSeed (position idx 0).1 (position idx 0).2 indices f = n)
    (hv0 : verifyLayer (m := Id) π key.publicSeed idx 0 n a = some n0)
    (hv1 : verifyLayer (m := Id) π key.publicSeed idx 1 n0 b = some n1)
    (hv2 : verifyLayer (m := Id) π key.publicSeed idx 2 n1 c = some key.root) :
    verifyBytes (m := Id) π (key.publicSeed ++ key.root) msg (rho ++ f ++ a ++ b ++ c) = true := by
  simp only [List.append_assoc]
  let tail := a ++ (b ++ c)
  let buf := rho ++ (f ++ tail)
  have hbuf : buf.length = signatureByteCount := by
    simp only [buf,tail,List.length_append,hr,hf,ha,hb,hc]
    decide
  have hp : (key.publicSeed ++ key.root).length = 2*valueBytes := by rw [List.length_append,hP,hroot]; rfl
  have hs : buf.drop 3186 = tail := by
    change ((rho ++ (f ++ tail)).drop (18+3168)) = _
    rw [←List.drop_drop,List.drop_left' hr,List.drop_left' hf]
  change verifyBytes (m := Id) π (key.publicSeed ++ key.root) msg buf = true
  unfold verifyBytes
  rw [ite_eq_right (by simp only [hp,hm,hbuf,ne_eq,not_true_eq_false,or_self,not_false_eq_true])]
  have hpk := List.take_left' (l₂ := key.root) hP
  have hpk' := List.drop_left' (l₂ := key.root) hP
  have hr0 : buf.take 18 = rho := List.take_left' hr
  have hr1 : buf.drop 18 = f ++ tail := List.drop_left' hr
  simp only [Bind.bind,Pure.pure,valueBytes,chainCount,forsTreeCount,forsTreeHeight,Nat.reduceAdd,Nat.reduceMul,
    hpk,hpk',hr0,hr1,hd,List.take_left' (l₂ := tail) hf,hoff,hs,tail,List.take_left' (l₂ := b++c) ha,
    List.drop_left' (l₂ := b++c) ha,hv0,List.take_left' (l₂ := c) hb,List.drop_left' (l₂ := c) hb,hv1,hv2,beq_self_eq_true]

/-- Every successful bounded production signature is accepted by the pinned verifier. -/
theorem native_sign_success (secret : SecretKey) (message : HashSig.Message) (limit : Nat) (bytes : Bytes)
    (h : FullSign.signBounded secret message limit = .ok bytes) :
    verifyBytes (m := Id) π (keygen (m := Id) π secret).1.bytes.toList message.bytes.toList bytes = true := by
  let key := KeyGen.derived secret
  let msg := message.bytes.toList
  let start := toNat ((keccak (m := Id) π (key.prfKey ++ key.publicSeed ++ messageFrame ++ msg)).take valueBytes)
  rw [FullSign.signBounded,← KeyGen.derived] at h
  change FullSign.signFromKey key message limit = .ok bytes at h
  dsimp only [FullSign.signFromKey] at h
  cases hr : randomizer (m := Id) π key msg limit start with
  | none => rw [hr] at h; contradiction
  | some found =>
    obtain ⟨rho,idx,indices⟩ := found
    rw [hr] at h
    dsimp only at h
    obtain ⟨hrlen,hd,hkeep,hi,hcount,hbound⟩ := randomizer_spec key msg limit start rho idx indices hr
    have hheight := (KeyGen.keygen_fields secret).2.2.2.1
    have hland : (position idx 2).2 < 1024 := by simpa only [key,topLayer,hheight,Nat.reducePow] using hkeep
    cases hf : forsSign (m := Id) π key.publicSeed key.seed (position idx 0).1 (position idx 0).2 indices with
    | mk n f =>
      rw [hf] at h
      dsimp only at h
      have fo := fors_recover_sign key idx indices hcount hbound
      dsimp only at fo
      rw [hf] at fo
      cases ha : FullSign.layerWithLimit key idx 0 n limit with
      | none => rw [ha] at h; contradiction
      | some pair =>
        obtain ⟨a,n0⟩ := pair
        rw [ha] at h
        dsimp only at h
        obtain ⟨hlenA,hvA,_⟩ := layer_signature_root secret idx 0 n limit (a,n0) hi hland (by decide) ha
        cases hb : FullSign.layerWithLimit key idx 1 n0 limit with
        | none => rw [hb] at h; contradiction
        | some pair =>
          obtain ⟨b,n1⟩ := pair
          rw [hb] at h
          dsimp only at h
          obtain ⟨hlenB,hvB,_⟩ := layer_signature_root secret idx 1 n0 limit (b,n1) hi hland (by decide) hb
          cases hc : FullSign.layerWithLimit key idx 2 n1 limit with
          | none => rw [hc] at h; contradiction
          | some pair =>
            obtain ⟨c,n2⟩ := pair
            rw [hc] at h
            change Except.ok (ε := FullSign.Failure) (rho ++ f ++ a ++ b ++ c) = .ok bytes at h
            cases h
            obtain ⟨hlenC,hvC,hroot⟩ := layer_signature_root secret idx 2 n1 limit (c,n2) hi hland (by decide) hc
            obtain ⟨hpk,hP,hK⟩ := generated_key secret
            rw [hpk]
            exact verify_fields key msg rho f a b c n n0 n1 idx indices hP hK message.bytes.length_toList
              hrlen fo.1 hlenA hlenB hlenC hd fo.2 hvA hvB (hvC.trans (congrArg some (hroot rfl)))

end RustCrypto.CanonicalCorrectness

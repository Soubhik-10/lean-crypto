module
public import LeanSphincs.SignLayer
public import LeanSphincs.SignFors
public import LeanSphincs.Randomizer
public import LeanSphincs.Verifier
import all V160.Roundtrip

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.keygen Spec.randomizer Spec.digest
  Spec.position Spec.forsSign signLayers
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "Seed" => Block 32#usize
local notation "Key" => Block 40#usize
local notation "Node" => Block 20#usize

private theorem fors_size : params.FORS_BYTES ⦃ n => n = 3740#usize ⦄ := by
  unfold params.FORS_BYTES params.FORS_OPENING_BYTES
  simp only [params.FORS_HEIGHT, params.FORS_TREES, params.NODE_BYTES, lift, bind_ok]
  step*

private theorem set_prefix (buf xs : List U8) (i n : Nat) (size : i + xs.length = n)
    (room : n ≤ buf.length) : (buf.setSlice! i xs).take n = buf.take i ++ xs := by
  have wrote : (buf.take i ++ xs).length = n := by simp; omega
  rw [List.setSlice!, Nat.min_eq_left (by omega), List.take_length, ← wrote, List.take_left]

/-- Convert all forty bytes, with no variable-length message case. -/
def messageOf (msg : Key) : Message := ⟨⟨(native msg.val).toArray, by simp [native]⟩⟩

private theorem message_bytes (msg : Key) : native msg.val = (messageOf msg).bytes.toList := by
  simp [messageOf]

/-- The two bounded searches and all signature bytes agree with the detailed
    reference result, including the exact layer on counter exhaustion. -/
theorem sign_prepared (seed : Seed) (key msg : Key) (top : tree.TopTree) (rho : Node)
    (sk : Spec.SecretKey) (m : Message) (hm : native msg.val = m.bytes.toList)
    (hs : sk.S = native seed.val) (hb : sk.b = 10) (hp : sk.P.length = 20)
    (hk : native key.val = sk.P ++ sk.root) (ht : CacheMatches top sk)
    (hr : native rho.val = (keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ native msg.val)).take Spec.N) :
    signing.sign_prepared seed msg 4294967296#u64 key top rho ⦃ out =>
      signedBytes out = signDetailed sk m ⦄ := by
  unfold signing.sign_prepared
  step with context_new_spec as ⟨ctx,hctx⟩
  step with find_randomizer key msg rho 4294967296#u64 sk hk hb as ⟨o,ho⟩
  rw [hr, show 4294967296 = Spec.ATTEMPTS from rfl] at ho
  unfold signDetailed
  simp only [← hm, ← ho]
  cases o with
  | none =>
    simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from]
    step*
    rfl
  | some candidate =>
    rcases candidate with ⟨r,d,idx⟩
    have hit := found _ _ _ _ _ _ _ ho.symm
    obtain ⟨_,digest,kept⟩ := hit
    rw [hb] at kept
    simp only [Sphincs.forsTreeHeight, Sphincs.forsTreeCount] at digest ⊢
    have addr : native (ctx.val.take 20) = sk.P := by
      have pk : native (key.val.take 20) = sk.P := by
        rw [show native (key.val.take 20) = (native key.val).take 20 by simp [native], hk]
        simp [hp]
      simpa [hctx] using pk
    simp only [Option.map_some, core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch]
    step as ⟨height,hheight⟩
    have he : height = params.LAYER_HEIGHTS.val[0]! := by simpa using hheight
    step with layer_position idx idx.val 0#usize (by decide) (by simp) height he as
      ⟨leaf,tr,_,hleaf,htr⟩
    simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.ZERO,
      alloy_primitives.bits.fixed.FixedBytes.as_slice, bind_ok,
      alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
      lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
    step as ⟨part,back,_,_,hback⟩
    step as ⟨copy,hcopy⟩
    step with set_tree as ⟨a,ha⟩
    rw [addr,htr] at ha
    step with fors_size as ⟨n,hn⟩
    rw [hn]
    step as ⟨stop,hstop⟩
    step as ⟨buf,restore,_,hlen,hrestore⟩
    step with sign_fors a seed d leaf buf sk.P _ hp (by scalar_tac) ha as
      ⟨node,next,field,hfors,hnext⟩
    step as ⟨off,hoff⟩
    have hprefix : native (next.val.take 20) = sk.P := by
      rw [show next.val.take 20 = (next.val.take 29).take 20 by rw [List.take_take]; rfl, hnext,
        show native ((a.val.take 29).take 20) = (native (a.val.take 29)).take 20 by simp [native], ha]
      simp [List.append_assoc,hp]
    step with sign_layers seed 4294967296#u64 top next idx _ node off sk hs hb hprefix ht kept (by decide)
      (by scalar_tac) as ⟨result,hresult⟩
    rw [← hs, hleaf] at hfors
    obtain ⟨_,len,bounds⟩ := bounds _ _ _ _ _ _ digest
    have size := (fors_roundtrip sk.P sk.S (Spec.position idx.val 0).1 (Spec.position idx.val 0).2 _ len bounds).1
    rw [← hfors] at size
    have length : field.val.length = 3740 := by simpa [native] using size
    have prior : (restore field).val.take 3760 = r.val ++ field.val := by
      rw [hrestore, set_prefix _ _ _ _ (by rw [length]) (by simp), hback, hcopy]
      have room : 20 ≤ (Aeneas.Std.Array.repeat 6772#usize 0#u8).val.length := by
        rw [Aeneas.Std.Array.repeat_val, List.length_replicate]
        decide
      rw [set_prefix _ _ _ _ (by simp) room, List.take_zero, List.nil_append]
      simp [Aeneas.Std.Array.to_slice]
    rw [hresult,prior,← hfors]
    simp only [native,List.map_append]

/-- An intact prepared key yields the detailed result for every message. -/
theorem cached_sign (key : signing.SigningKey) (msg : Key)
    (hk : native key.public_key.val =
      (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).1)
    (ht : CacheMatches key.top (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).2) :
    signing.SigningKey.sign key msg ⦃ out =>
      signedBytes out = signDetailed
        (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).2 (messageOf msg) ⦄ := by
  have fields := keygen_fields ⟨(native key.seed.val).toArray, by simp [native]⟩
  simp only [_root_.Vector.toList] at fields
  obtain ⟨pk,_,hp,_,_,hb,_,hs⟩ := fields
  have limit : signing.COUNTER_LIMIT = ok 4294967296#u64 := by
    unfold signing.COUNTER_LIMIT
    rfl
  unfold signing.SigningKey.sign
  step with expand_key as ⟨p,prf,hp',hprf⟩
  step with randomizer_bytes as ⟨rho,hr⟩
  rw [hp', hprf, run_hash] at hr
  simp only [limit, Array.Insts.ZeroizeZeroize.zeroize, bind_ok]
  exact sign_prepared key.seed key.public_key msg key.top rho _ (messageOf msg)
    (message_bytes msg) hs hb hp (hk.trans pk) ht hr

/-- One-shot signing has the same result, including both failure variants. -/
theorem sign_reference (seed : Seed) (msg : Key) :
    signing.sign seed msg ⦃ out =>
      signedBytes out = signDetailed
        (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 (messageOf msg) ⦄ := by
  rw [← cached_eq_one_shot]
  step with prepared_keygen as ⟨key,hs,hk,ht⟩
  subst seed
  exact cached_sign key msg hk ht

/-- Every successful translated signature verifies with the standalone
    translated public key generated from the same seed. -/
theorem signing_roundtrip (seed : Seed) (key msg : Key) (sig : Block 6772#usize)
    (hkey : signing.key_gen seed = ok key) (hsig : signing.sign seed msg = ok (.Ok sig)) :
    verify key msg sig.to_slice = ok true := by
  have hk := standalone_keygen seed
  have hs := sign_reference seed msg
  rw [hkey, WP.spec_ok] at hk
  rw [hsig, WP.spec_ok] at hs
  apply verify_signed key msg sig.to_slice ⟨(native seed.val).toArray, by simp [native]⟩
    (messageOf msg) (message_bytes msg)
  · simpa only [_root_.Vector.toList, List.toList_toArray] using hk
  · rw [← sign_erasure]
    simp [_root_.Vector.toList, ← hs, signedBytes, Aeneas.Std.Array.to_slice, Except.toOption]

end V160.Source

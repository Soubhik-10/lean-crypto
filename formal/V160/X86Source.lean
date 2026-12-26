module
public import X86Paths
public import X86Selection

@[expose] public section
namespace V160.X86.Selected
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig

/-- The extracted control plan instantiates every theorem below. The
    right side in each result describes this build, including its SIMD
    search width. The left side uses the checked Rust scalar interface. -/
theorem standalone (seed : Source.Block 32#usize) :
    signing.key_gen seed ⦃ pk => Source.native pk.val =
      (keygen plan (Source.native seed.val) Spec.Profile.standard.b).1 ⦄ := by
  simp only [keygen_eq plan configuration.1]
  exact Source.standalone_keygen seed

theorem cached (key : signing.SigningKey) (msg : Source.Block 40#usize)
    (hk : Source.native key.public_key.val =
      (keygen plan (Source.native key.seed.val) Spec.Profile.standard.b).1)
    (ht : Source.CacheMatches key.top
      (keygen plan (Source.native key.seed.val) Spec.Profile.standard.b).2) :
    signing.SigningKey.sign key msg ⦃ out =>
      Source.signedBytes out = prepared plan
        (keygen plan (Source.native key.seed.val) Spec.Profile.standard.b).2 (Source.messageOf msg) ⦄ := by
  simp only [keygen_eq plan configuration.1] at hk ht ⊢
  simp only [prepared_eq plan configuration.1 _ (keygen_top (Source.native key.seed.val)).1]
  exact Source.cached_sign key msg hk ht

theorem sign_detailed (seed : Source.Block 32#usize) (msg : Source.Block 40#usize) :
    signing.sign seed msg ⦃ out => Source.signedBytes out =
      oneShot plan (Source.native seed.val) (Source.messageOf msg) ⦄ := by
  simp only [one_shot plan configuration.1]
  exact Source.sign_reference seed msg

theorem verification (key msg : Source.Block 40#usize) (sig : Slice U8) :
    verify key msg sig = ok (verifier plan (Source.native key.val) (Source.native msg.val)
      (Source.native sig.val)) := arbitrary_slice plan configuration.1 key msg sig

end V160.X86.Selected

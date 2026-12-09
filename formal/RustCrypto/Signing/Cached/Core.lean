module
public import RustCrypto.Signing.Cached.New
public import RustCrypto.Signing.Cached.FromTop
public import RustCrypto.Signing.Full.Core
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Cached
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- The actual public-key accessor returns the prepared seed's canonical key. -/
@[step] theorem public_key_ethlib_spec (key : lean_sphincs.cached.SigningKey)
    (secret : Aeneas.Std.Array U8 32#usize) (hvalid : valid key secret) :
    lean_sphincs.cached.SigningKey.impl.public_key key ⦃ out =>
      RustCrypto.bytes out.val = EthLib.Cryptography.Sphincs.encodePublicKey (KeyGen.publicKey (nativeSeed secret)) ⦄ := by
  simpa only [lean_sphincs.cached.SigningKey.impl.public_key,WP.spec_ok] using public_key_bytes key secret hvalid

/-- Cached signing refines the same complete bounded signer, including its exact first-layer error. -/
@[step] theorem sign_with_limit_ethlib_spec (key : lean_sphincs.cached.SigningKey)
    (secret message : Aeneas.Std.Array U8 32#usize) (limit : U64) (hvalid : valid key secret) :
    lean_sphincs.cached.SigningKey.sign_with_limit key message limit ⦃ out =>
      FullSign.nativeResult out = FullSign.Native.signWithLimit (nativeSeed secret) (nativeSeed message) limit.val ⦄ := by
  obtain ⟨hsecret,seed,root,hseed,hkey,hroot,hcache⟩ := hvalid
  unfold lean_sphincs.cached.SigningKey.sign_with_limit
  rw [hsecret]
  step with KeyMaterial.expand_key_ethlib_spec secret as ⟨preparedSeed,skPrf,hpreparedSeed,hskPrf⟩
  have heq : preparedSeed = seed := node_eq_of_native_eq preparedSeed seed (hpreparedSeed.trans hseed.symm)
  subst preparedSeed
  step with FullSign.sign_prepared_refinement secret message seed skPrf key.public_key key.top root limit
    hseed hskPrf hkey hroot hcache as ⟨out,hout⟩
  exact FullSign.public_refinement_native secret message limit out hout

/-- The public cached signer uses the same full counter range for every immutable reuse. -/
@[step] theorem sign_ethlib_spec (key : lean_sphincs.cached.SigningKey)
    (secret message : Aeneas.Std.Array U8 32#usize) (hvalid : valid key secret) :
    lean_sphincs.cached.SigningKey.sign key message ⦃ out =>
      FullSign.nativeResult out = FullSign.Native.signWithLimit (nativeSeed secret) (nativeSeed message) 4294967296 ⦄ := by
  unfold lean_sphincs.cached.SigningKey.sign
  step with FullSign.counter_limit_spec as ⟨limit,hlimit⟩
  step with sign_with_limit_ethlib_spec key secret message limit hvalid as ⟨out,hout⟩
  simpa only [hlimit] using hout

end RustCrypto.Cached

module
public import RustCrypto.Signing.Cached.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Cached
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- Installing a canonically built top tree preserves the same cache invariant. -/
@[step] theorem from_top_ethlib_spec (secret : Aeneas.Std.Array U8 32#usize)
    (cache : lean_sphincs.tree.TopTree) (seed : Node)
    (hseed : nativeNode seed = KeyMaterial.publicSeed (nativeSeed secret))
    (hcache : TopCache.validThrough cache.nodes seed secret 10) :
    lean_sphincs.cached.SigningKey.from_top secret cache ⦃ key => valid key secret ⦄ := by
  unfold lean_sphincs.cached.SigningKey.from_top
  step with KeyMaterial.expand_key_ethlib_spec secret as ⟨preparedSeed,skPrf,hpreparedSeed,hskPrf⟩
  have heq : preparedSeed = seed := node_eq_of_native_eq preparedSeed seed (hpreparedSeed.trans hseed.symm)
  subst preparedSeed
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray,Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head,restoreHead,hhead,hlen,hrestoreHead⟩
  step as ⟨copiedSeed,hcopiedSeed⟩
  step as ⟨tail,restoreTail,htail,htailLen,hrestoreTail⟩
  step with TopCache.root_ethlib_spec cache seed secret hcache as ⟨root,hroot⟩
  step as ⟨copiedRoot,hcopiedRoot⟩
  have hkey : (restoreTail copiedRoot).val = seed.val ++ root.val := by
    rw [hrestoreTail,hcopiedRoot,hrestoreHead,hcopiedSeed]
    simp [List.setSlice!,Aeneas.Std.Array.repeat_val,Aeneas.Std.Array.to_slice,List.take_of_length_le]
  have hcanonical : nativeNode root = (KeyGen.publicKey (nativeSeed secret)).root := by
    unfold KeyGen.publicKey
    rw [←hseed]
    exact hroot
  exact ⟨rfl,seed,root,hseed,hkey,hcanonical,hcache⟩

end RustCrypto.Cached

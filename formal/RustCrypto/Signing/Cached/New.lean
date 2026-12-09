module
public import RustCrypto.Signing.Cached.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Cached
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- The actual cache constructor stores the canonical public key and all top-tree levels. -/
@[step] theorem new_ethlib_spec (secret : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.cached.SigningKey.new secret ⦃ key => valid key secret ⦄ := by
  unfold lean_sphincs.cached.SigningKey.new
  step with KeyMaterial.expand_key_ethlib_spec secret as ⟨seed,skPrf,hseed,hskPrf⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray,Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head,restoreHead,hhead,hlen,hrestoreHead⟩
  step as ⟨copiedSeed,hcopiedSeed⟩
  have hseedPrefix : (restoreHead copiedSeed).val.take 16 = seed.val := by
    rw [hrestoreHead,hcopiedSeed]
    simp [List.setSlice!,Aeneas.Std.Array.repeat_val,Aeneas.Std.Array.to_slice,List.take_of_length_le]
  step with ContextFrame.context_frame_spec (restoreHead copiedSeed) seed hseedPrefix as ⟨address,haddress⟩
  step with TopCache.new_ethlib_spec address seed secret .bottom 0 haddress as ⟨cache,topAddress,hcache,htopFrame⟩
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

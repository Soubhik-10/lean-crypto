module
public import RustCrypto.Tree.Cache.New
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Cached
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib

/-- The immutable borrowed seed, public key and every cached level agree. -/
def valid (key : lean_sphincs.cached.SigningKey) (secret : Aeneas.Std.Array U8 32#usize) : Prop :=
  key.seed = secret ∧ ∃ seed root : Node,
    nativeNode seed = KeyMaterial.publicSeed (nativeSeed secret) ∧
    key.public_key.val = seed.val ++ root.val ∧
    nativeNode root = (KeyGen.publicKey (nativeSeed secret)).root ∧
    TopCache.validThrough key.top.nodes seed secret 10

theorem node_eq_of_native_eq (left right : Node) (h : nativeNode left = nativeNode right) : left = right := by
  apply Aeneas.Std.Array.ext
  apply ByteBridge.native_list_injective
  have hv := congrArg Vector.toList h
  simpa only [native_node_list] using hv

theorem public_key_bytes (key : lean_sphincs.cached.SigningKey) (secret : Aeneas.Std.Array U8 32#usize)
    (hvalid : valid key secret) :
    RustCrypto.bytes key.public_key.val = EthLib.Cryptography.Sphincs.encodePublicKey (KeyGen.publicKey (nativeSeed secret)) := by
  obtain ⟨_,seed,root,hseed,hkey,hroot,_⟩ := hvalid
  apply ByteArray.ext
  apply _root_.Array.toList_inj.1
  rw [source_bytes_list,hkey,List.map_append,←native_node_list seed,←native_node_list root,hroot,hseed]
  unfold KeyGen.publicKey EthLib.Cryptography.Sphincs.encodePublicKey
  rfl

end RustCrypto.Cached

module
public import RustCrypto.Wots.PublicLeafBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ContextFrame
open RustCrypto.WotsChain RustCrypto.WotsEthlib

@[step] theorem context_frame_spec (key : Aeneas.Std.Array U8 36#usize) (seed : Node)
    (hseed : key.val.take 18 = seed.val) :
    lean_sphincs.hash.HashContext.new key ⦃ out => out.val.take 18 = seed.val ⦄ := by
  apply WP.spec_mono (RustCrypto.context_new_spec key)
  intro out hout
  simp [hout, hseed]

@[step] theorem set_tree_frame_spec (address : Address) (seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.hash.HashContext.set_tree address (stepWord layer.val) ⟨BitVec.ofNat 64 tree.val⟩
      ⦃ out => out.val.take 27 = treePrefix seed layer tree ⦄ := by
  apply WP.spec_mono (RustCrypto.set_tree_spec _ _ _)
  intro out hout
  simp [hout, treePrefix, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append,
    List.drop_append, List.append_assoc, List.take_of_length_le, hseed]

theorem tree_seed (address : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (htree : address.val.take 27 = treePrefix seed layer tree) : address.val.take 18 = seed.val := by
  have h := congrArg (List.take 18) htree
  simpa [treePrefix, List.take_take, List.take_append, List.take_of_length_le] using h

end RustCrypto.ContextFrame

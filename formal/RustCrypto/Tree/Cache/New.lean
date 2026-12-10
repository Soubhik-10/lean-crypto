module
public import RustCrypto.Tree.Cache.LeafLoop
public import RustCrypto.Tree.Cache.LevelsLoop
public import RustCrypto.Hash.ContextFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- The complete actual top-tree constructor caches the canonical nodes at every level. -/
@[step] theorem new_statement_spec (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (key : Sphincs.SigningKey)
    (hpk : nativeNode seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.tree.TopTree.new address secret ⦃ out =>
      valid out.1 key ∧ topFrame out.2 seed ⦄ := by
  unfold lean_sphincs.tree.TopTree.new
  simp only [lift,bind_ok,Aeneas.Std.Array.to_slice,Slice.len]
  step as ⟨lastLayer,hlastLayer⟩
  simp [Slice.from_val,lean_sphincs.params.LAYER_HEIGHTS,Aeneas.Std.Array.make] at hlastLayer
  have hl : lastLayer.val = 2 := by scalar_tac
  have hcast : UScalar.cast .U32 lastLayer = stepWord Sphincs.topLayer := by
    apply UScalar.eq_of_val_eq
    change (UScalar.cast .U32 lastLayer).val = 2
    scalar_tac
  rw [hcast]
  have hz : (⟨BitVec.ofNat 64 0⟩ : U64) = 0#u64 := rfl
  have htop := ContextFrame.set_tree_frame_spec address seed Sphincs.topLayer 0 hseed
  rw [hz] at htop
  step with htop as ⟨topAddress,htopFrame⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  let initial : Nodes := Aeneas.Std.Array.repeat 2048#usize (Aeneas.Std.Array.repeat 18#usize 0#u8)
  step with all_leaves_spec topAddress initial seed secret key hpk hsk htopFrame as ⟨afterLeaves,nodes,hafterLeaves,hleaves⟩
  step with top_leaves_spec as ⟨limit,hlimit⟩
  rw [hlimit]
  step as ⟨limitWidth,hlimitWidth⟩
  have hw : limitWidth.val = 512 := by scalar_tac
  step with levels_loop_spec afterLeaves nodes seed key hpk limitWidth hw hafterLeaves hleaves
    as ⟨finalAddress,finalNodes,hfinalFrame,hfinalNodes⟩
  step as ⟨kept,hkept⟩
  have hk : kept = finalNodes[1]! := by simpa using hkept
  have hv := hfinalNodes 10 (by decide) 0 (by simp [width])
  simp only [width_top, Nat.add_zero] at hv
  have hcanonical : nativeNode kept = BuildRoot.levelNode (BuildRoot.treeLevels key 2 0 10) 10 0 := by
    rw [hk, hv, BuildRoot.tree_levels_root, value]
  step with top_root_statement_spec finalAddress seed kept secret hfinalFrame as ⟨root,surrogates,after,hr,hs,ha⟩
  step as ⟨updated,hu⟩
  refine ⟨⟨?_,?_,?_⟩,ha⟩
  · intro z hz j hj
    have hwidth : 2 ≤ width z := width_antitone z 9 hz
    have hbound : width z + j < 2048 := by have := width_bounded z; omega
    rw [hu, array_set_read _ _ _ _ hbound, ite_eq_right (by change width z+j ≠ 1; omega)]
    exact hfinalNodes z (by omega) j hj
  · rw [hu, array_set_read _ _ _ _ (by decide), ite_eq_left (show 1 = (1#usize).val from rfl)]
    simpa only [canonicalRoot, hpk, RustCrypto.AddressBridge.native_list, hsk, hcanonical] using hr
  · simpa only [hpk, RustCrypto.AddressBridge.native_list, hsk] using hs

@[step] theorem root_statement_spec (cache : lean_sphincs.tree.TopTree) (key : Sphincs.SigningKey)
    (hvalid : valid cache key) :
    lean_sphincs.tree.TopTree.root cache ⦃ out => nativeNode out = canonicalRoot key ⦄ := by
  unfold lean_sphincs.tree.TopTree.root
  step as ⟨root,hroot⟩
  have he : root = cache.nodes[1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos cache.nodes.val 1 (by scalar_tac)]
    exact hroot
  rw [he]
  exact hvalid.2.1

end RustCrypto.TopCache

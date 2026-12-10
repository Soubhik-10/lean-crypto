module
public import RustCrypto.Tree.Cache.Model
public import RustCrypto.Wots.PublicLeafBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem leaf_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : Sphincs.SigningKey)
    (hpk : nativeNode seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed)
    (index : Usize) (hindex : index.val < 1024)
    (hframe : topFrame address seed) :
    lean_sphincs.tree.TopTree.new_loop0.body secret address nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          topFrame nextAddress seed ∧
          ∃ (leaf : Node) (slot : Usize), slot.val = 1024+index.val ∧ nextNodes = nodes.set slot leaf ∧
            nativeNode leaf = value key 0 index.val ⦄ := by
  have hmax := cache_index_bound
  unfold lean_sphincs.tree.TopTree.new_loop0.body
  step with top_leaves_spec as ⟨limit,hlimit⟩
  rw [hlimit]
  have hrun : index < 1024#usize := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨leafIndex,hleafIndex⟩
  have hi : leafIndex.val = index.val := by scalar_tac
  have word : stepWord index.val = leafIndex := by
    apply UScalar.eq_of_val_eq
    change index.val % 4294967296 = leafIndex.val
    rw [hi, Nat.mod_eq_of_lt (by omega)]
  rw [← word]
  step with public_leaf_statement 2 0 index.val address seed secret hframe
    as ⟨outLeaf,nextAddress,hout,hnextFrame⟩
  step as ⟨slot,hslot⟩
  step as ⟨nextNodes,hnextNodes⟩
  step as ⟨nextIndex,hnextIndex⟩
  refine ⟨hnextIndex,hnextFrame.trans hframe,outLeaf,slot,?_,hnextNodes,?_⟩
  · scalar_tac
  · rw [value_zero]
    simpa only [hpk, RustCrypto.AddressBridge.native_list, hsk] using hout

end RustCrypto.TopCache

module
public import RustCrypto.Tree.Cache.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem leaf_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : Sphincs.KeyGenerationAndSigning.ExpandedKey)
    (hpk : RustCrypto.AddressBridge.asBits seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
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
  let leaf := Sphincs.leafOfNat index.val
  have hleaf : leaf.val = index.val := Nat.mod_eq_of_lt hindex
  have word : stepWord leaf.val = leafIndex := by
    apply UScalar.eq_of_val_eq
    change leaf.val % 4294967296 = leafIndex.val
    rw [hleaf, hi, Nat.mod_eq_of_lt (by omega)]
  rw [← word]
  step with public_leaf_statement key Sphincs.topLayer 0 leaf address seed secret hpk hsk hframe
    as ⟨outLeaf,nextAddress,hout,hnextFrame⟩
  step as ⟨slot,hslot⟩
  case hmax => change 1024+index.val ≤ Usize.max; omega
  step as ⟨nextNodes,hnextNodes⟩ <;> try (solve | scalar_tac)
  step as ⟨nextIndex,hnextIndex⟩ <;> try (solve | scalar_tac)
  refine ⟨hnextIndex,hnextFrame.trans hframe,outLeaf,slot,?_,hnextNodes,?_⟩
  · scalar_tac
  · rw [value_zero]
    exact hout

end RustCrypto.TopCache

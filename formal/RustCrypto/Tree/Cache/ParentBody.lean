module
public import RustCrypto.Tree.Cache.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

@[step] theorem parent_body_spec (address : Address) (nodes : Nodes) (seed : Node)
    (height width index : Usize) (hheight : height.val ≤ 10) (hwidth : width.val ≤ 512)
    (hindex : index.val < width.val) (hframe : topFrame address seed) :
    lean_sphincs.tree.TopTree.new_loop1_loop0.body width height address nodes index ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextAddress,nextNodes,nextIndex) => nextIndex.val = index.val+1 ∧
          topFrame nextAddress seed ∧
          ∃ (root : Node) (slot : Usize), slot.val = width.val+index.val ∧ nextNodes = nodes.set slot root ∧
            nativeNode root = Sphincs.Verification.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600
              (asBits seed) (.node Sphincs.topLayer 0 height.val index.val) (Sphincs.nodePayload
              (nativeNode (nodes[2*(width.val+index.val)]!)) (nativeNode (nodes[2*(width.val+index.val)+1]!))) ⦄ := by
  have hmax := cache_index_bound
  unfold lean_sphincs.tree.TopTree.new_loop1_loop0.body
  have hrun : index < width := by scalar_tac
  simp only [ite_eq_left hrun,lean_sphincs.tree.HYPERTREE]
  step as ⟨slot,hslot⟩
  case hmax => omega
  step with WotsSource.domain_spec as ⟨scopedAddress,hscoped⟩
  step as ⟨height32,hheight32⟩
  step as ⟨index32,hindex32⟩
  have hh : height32.val = height.val := by scalar_tac
  have hi : index32.val = index.val := by scalar_tac
  step with RustCrypto.set_position_spec as ⟨currentAddress,hcurrent⟩
  step as ⟨leftIndex,hleftIndex⟩ <;> try (solve | scalar_tac)
  have hlv : leftIndex.val = 2*(width.val+index.val) := by scalar_tac
  step as ⟨left,hleft⟩ <;> try (solve | scalar_tac)
  have hl : left = nodes[2*(width.val+index.val)]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(width.val+index.val)) (by scalar_tac)]
    simpa only [hlv] using hleft
  step as ⟨rightIndex,hrightIndex⟩ <;> try (solve | scalar_tac)
  have hrv : rightIndex.val = 2*(width.val+index.val)+1 := by scalar_tac
  step as ⟨right,hright⟩ <;> try (solve | scalar_tac)
  have hr : right = nodes[2*(width.val+index.val)+1]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos nodes.val (2*(width.val+index.val)+1) (by scalar_tac)]
    simpa only [hrv] using hright
  step with BuildRoot.positioned_xmss_parent address currentAddress seed Sphincs.topLayer 0 height32 index32
    left right hframe (by simp only [hcurrent, hscoped, positioned, Aeneas.Std.Array.from_val]) as ⟨root,nextAddress,hroot,hnextFrame⟩
  step as ⟨nextNodes,hnextNodes⟩ <;> try (solve | scalar_tac)
  step as ⟨nextIndex,hnextIndex⟩ <;> try (solve | scalar_tac)
  refine ⟨hnextIndex,hnextFrame,root,slot,hslot,hnextNodes,?_⟩
  rw [hh,hi,hl,hr] at hroot
  exact hroot

end RustCrypto.TopCache

module
public import RustCrypto.Tree.Build.Finish
public import RustCrypto.Hash.AddressBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge
open lean_sphincs.tree (TreeKind)

/-- Each recursive call computes the requested node of the indexed Merkle tree.
The frame hypothesis carries the public seed, layer and tree across sibling calls. -/
theorem build_subtree_root_spec (value : Nat → Nat → Sphincs.Digest) (frame : Address → Prop)
    (seed : Aeneas.Std.Array U8 32#usize)
    (hleaf : ∀ (address : Address) (index : U32), index.val < 1024 → frame address →
      lean_sphincs.tree.tree_leaf address seed .Xmss index ⦃ out =>
        asBits out.1.1 = value 0 index.val ∧ frame out.2.1 ∧ out.2.2 = .Xmss ⦄)
    (hparent : ∀ (address : Address) (h i : U32) (left right : Node), 0 < h.val → h.val ≤ 10 →
      i.val < 2^(10-h.val) → frame address → asBits left = value (h.val-1) (2*i.val) →
      asBits right = value (h.val-1) (2*i.val+1) →
      lean_sphincs.tree.tree_parent address .Xmss h i left right ⦃ out =>
        asBits out.1 = value h.val i.val ∧ frame out.2 ⦄)
    (n : Nat) (address : Address) (height index target : U32) (path : Slice Node)
    (hvalue : height.val = n) (hh : n ≤ 10) (hi : index.val < 2^(10-n)) (hf : frame address) :
    lean_sphincs.tree.build_subtree address seed .Xmss (height, index) target path ⦃ out =>
      asBits out.1.1 = value n index.val ∧ frame out.2.1 ∧ out.2.2.1 = .Xmss ⦄ := by
  induction n generalizing address height index path with
  | zero =>
    have hz : height = 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_left hz, Aeneas.Std.bind_assoc]
    step with hleaf address index (by simpa using hi) hf as ⟨leafResult, hl, hlf, hlk⟩
    rcases leafResult with ⟨⟨leaf, secret⟩, next, kind⟩
    have choose : (if index = target then ok secret else alloy_primitives.bits.fixed.FixedBytes.ZERO 18#usize)
        ⦃ _ => True ⦄ := by split <;> simp [alloy_primitives.bits.fixed.FixedBytes.ZERO, WP.spec_ok]
    step with choose as ⟨selected⟩
    apply WP.spec_mono (finish_spec next kind path height index target leaf selected (by scalar_tac))
    intro out hout
    rw [hout.1, hout.2.1, hout.2.2]
    exact ⟨hl, hlf, hlk⟩
  | succ n ih =>
    have hn : height ≠ 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_right hn, Aeneas.Std.bind_assoc]
    have hp : 2^(10-n) = 2*2^(10-(n+1)) := by
      have h : 10-n = (10-(n+1))+1 := by omega
      rw [h, Nat.pow_succ]
      omega
    have bound : 2^(10-(n+1)) ≤ 1024 :=
      calc _ ≤ 2^10 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
           _ = 1024 := by decide
    have hib : index.val < 1024 := by omega
    step as ⟨child, hc⟩
    step as ⟨idx, hidx⟩
    step with ih address child idx path (by scalar_tac) (by omega) (by rw [hidx, hp]; omega) hf
      as ⟨lres, hl, hlf, hlk⟩
    rcases lres with ⟨⟨left, leftSecret⟩, afterLeft, leftKind, leftPath⟩
    dsimp only at hl hlf hlk
    rw [hlk]
    step as ⟨ri, hri⟩
    step with ih afterLeft child ri leftPath (by scalar_tac) (by omega) (by rw [hri, hidx, hp]; omega) hlf
      as ⟨rres, hr, hrf, hrk⟩
    rcases rres with ⟨⟨right, rightSecret⟩, afterRight, rightKind, rightPath⟩
    dsimp only at hr hrf hrk
    rw [hrk]
    step with hparent afterRight height index left right (by omega) (by omega) (by simpa only [hvalue] using hi)
        hrf (by simpa only [hvalue, Nat.add_one_sub_one, hidx, Nat.mul_comm] using hl)
        (by simpa only [hvalue, Nat.add_one_sub_one, hri, hidx, Nat.mul_comm] using hr)
      as ⟨pres, hpv, hpf⟩
    rcases pres with ⟨node, finalAddress⟩
    step as ⟨shifted, hshift⟩
    step as ⟨parity, hparity⟩
    have choose : (if parity = 0#u32 then ok leftSecret else ok rightSecret) ⦃ _ => True ⦄ := by
      split <;> simp [WP.spec_ok]
    step with choose as ⟨selected⟩
    apply WP.spec_mono (finish_spec finalAddress .Xmss rightPath height index target node selected (by omega))
    intro out hout
    rw [hout.1, hout.2.1, hout.2.2]
    exact ⟨by simpa only [hvalue] using hpv, hpf, rfl⟩

end RustCrypto.BuildRoot

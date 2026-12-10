module
public import RustCrypto.Tree.Build.PathPatch
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
open lean_sphincs.tree (TreeKind)

/-- Result and authentication-path writes of the streaming tree traversal. At each
subtree boundary the tree kind carries the reader for the first unconsumed leaf. -/
theorem subtree_path (value : Nat → Nat → Sphincs.Bytes) (frame : Address → Prop) (kind : Nat → TreeKind)
    (seed : Aeneas.Std.Array U8 32#usize)
    (hleaf : ∀ (address : Address) (i : U32), i.val < 1024 → frame address →
      lean_sphincs.tree.tree_leaf address seed (kind i.val) i ⦃ out =>
        TweakableBridge.nativeNode out.1.1 = value 0 i.val ∧ frame out.2.1 ∧ out.2.2 = kind (i.val+1) ⦄)
    (hparent : ∀ (address : Address) (h i : U32) (left right : Node), 0 < h.val → h.val ≤ 10 →
      i.val < 2^(10-h.val) → frame address → TweakableBridge.nativeNode left = value (h.val-1) (2*i.val) →
      TweakableBridge.nativeNode right = value (h.val-1) (2*i.val+1) →
      lean_sphincs.tree.tree_parent address (kind ((i.val+1)*2^h.val)) h i left right ⦃ out =>
        TweakableBridge.nativeNode out.1 = value h.val i.val ∧ frame out.2 ⦄)
    (n : Nat) (address : Address) (height index target : U32) (path : Slice Node)
    (hvalue : height.val = n) (hh : n ≤ 10) (hi : index.val < 2^(10-n)) (hf : frame address) :
    lean_sphincs.tree.build_subtree address seed (kind (index.val*2^n)) (height, index) target path ⦃ out =>
      TweakableBridge.nativeNode out.1.1 = value n index.val ∧ frame out.2.1 ∧ out.2.2.1 = kind ((index.val+1)*2^n) ∧
      out.2.2.2.val.map TweakableBridge.nativeNode = patch (fun z => value z (siblingIndex target.val z)) n index.val target.val
        (path.val.map TweakableBridge.nativeNode) ⦄ := by
  induction n generalizing address height index path with
  | zero =>
    have hz : height = 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Nat.pow_zero, Nat.mul_one, Aeneas.Std.uncurry, ite_eq_left hz, Aeneas.Std.bind_assoc]
    step with hleaf address index (by simpa using hi) hf as ⟨leafResult, hv, hlf, hlk⟩
    rcases leafResult with ⟨⟨leaf, secret⟩, next, k⟩
    have choose : (if index = target then ok secret else alloy_primitives.bits.fixed.FixedBytes.ZERO 18#usize)
        ⦃ _ => True ⦄ := by split <;> simp [alloy_primitives.bits.fixed.FixedBytes.ZERO, WP.spec_ok]
    step with choose as ⟨selected⟩
    apply WP.spec_mono (WP.spec_and (finish_spec next k path height index target leaf selected (by scalar_tac))
      (finish_path_spec next k path height index target leaf selected (by scalar_tac)))
    rintro out ⟨⟨hpair, ha, hk⟩, hp⟩
    rw [hpair, ha, hk, hp, hvalue, patch_zero]
    refine ⟨hv, hlf, hlk, ?_⟩
    by_cases hw : index.val = siblingIndex target.val 0
    · have hraw := hw
      unfold siblingIndex at hraw
      simp only [ite_eq_left hw, ite_eq_left hraw, List.map_set]
      rw [← hw]
      exact congrArg (fun x => (path.val.map TweakableBridge.nativeNode).set 0 x) hv
    · simp only [ite_eq_right hw, ite_eq_right (show index.val ≠ target.val / 2^0 ^^^ 1 from hw)]
  | succ n ih =>
    have hn : height ≠ 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_right hn, Aeneas.Std.bind_assoc]
    have hpow : 2^(10-n) = 2*2^(10-(n+1)) := by
      have h : 10-n = (10-(n+1))+1 := by omega
      rw [h, Nat.pow_succ]
      omega
    have bound : 2^(10-(n+1)) ≤ 1024 :=
      calc _ ≤ 2^10 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
           _ = 1024 := by decide
    have hib : index.val < 1024 := by omega
    step as ⟨child, hc⟩
    step as ⟨idx, hidx⟩
    have hlstart : index.val*2^(n+1) = idx.val*2^n := by
      rw [hidx, Nat.pow_succ]; ac_rfl
    rw [hlstart]
    step with ih address child idx path (by scalar_tac) (by omega) (by rw [hidx, hpow]; omega) hf
      as ⟨lres, hl, hlf, hlk, hlp⟩
    rcases lres with ⟨⟨left, leftSecret⟩, afterLeft, leftKind, leftPath⟩
    dsimp only at hl hlf hlk hlp
    rw [hlk]
    step as ⟨ri, hri⟩
    rw [← hri]
    step with ih afterLeft child ri leftPath (by scalar_tac) (by omega) (by rw [hri, hidx, hpow]; omega) hlf
      as ⟨rres, hr, hrf, hrk, hrp⟩
    rcases rres with ⟨⟨right, rightSecret⟩, afterRight, rightKind, rightPath⟩
    dsimp only at hr hrf hrk hrp
    have hend : (ri.val+1)*2^n = (index.val+1)*2^height.val := by
      rw [hri, hidx, hvalue, Nat.pow_succ]
      ring
    rw [hrk, hend]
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
    apply WP.spec_mono (WP.spec_and (finish_spec finalAddress _ rightPath height index target node selected (by omega))
      (finish_path_spec finalAddress _ rightPath height index target node selected (by omega)))
    rintro out ⟨⟨hpair, ha, hk⟩, hp⟩
    dsimp only at hpv hpf
    rw [hpair, ha, hk, hp, hvalue, patch_succ]
    refine ⟨by simpa only [hvalue] using hpv, hpf, rfl, ?_⟩
    by_cases hw : index.val = siblingIndex target.val (n+1)
    · have hraw := hw
      unfold siblingIndex at hraw
      rw [ite_eq_left hw, ite_eq_left hraw, List.map_set, hrp, hlp, hri, hidx, ← hw]
      simp only [hpv, hvalue, Nat.mul_comm]
    · have hraw := hw
      unfold siblingIndex at hraw
      rw [ite_eq_right hw, ite_eq_right hraw, hrp, hlp, hri, hidx]
      simp only [Nat.mul_comm]

end RustCrypto.BuildRoot

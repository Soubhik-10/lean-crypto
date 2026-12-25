module
public import LeanSphincs.Counter

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.wotsCounter
set_option maxHeartbeats 1800000

private theorem be64 (x : U64) :
    native (core.num.U64.to_be_bytes x).val = Spec.be 8 x.val := by
  have bound : x.bv.toNat < 18446744073709551616 := x.bv.isLt
  simp [native, core.num.U64.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Spec.be, List.range_succ]
  repeat' constructor
  all_goals apply UInt8.toNat_inj.1
  all_goals simp only [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.val]
  all_goals norm_num1
  all_goals simp only [U64.bv] at *
  all_goals omega

theorem set_tree (a : hash.HashContext) (layer : U32) (tree : U64) :
    hash.HashContext.set_tree a layer tree ⦃ out =>
      native (out.val.take 29) =
        native (a.val.take 20) ++ Spec.be 1 layer.val ++ Spec.be 8 tree.val ⦄ := by
  have h : hash.HashContext.set_tree a layer tree ⦃ out =>
      out.val = (a.val.set 20 (UScalar.cast .U8 layer)).setSlice!
        21 (core.num.U64.to_be_bytes tree).val ⦄ := by
    unfold hash.HashContext.set_tree
    simp only [params.NODE_BYTES]
    step*
    simp_all [core.num.U64.to_be_bytes]
  apply WP.spec_mono h
  intro out ho
  have one : Spec.be 1 layer.val = [UInt8.ofBitVec (UScalar.cast .U8 layer).bv] := by
    simp [Spec.be, List.range_succ]
    rfl
  rw [← be64, one]
  simp [native, ho, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append,
    List.drop_append, List.append_assoc, List.take_of_length_le]

theorem domain_address (a : hash.HashContext) (tag leaf : U32) (p : Bytes) (l t : Nat)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    hash.HashContext.set_domain a tag leaf ⦃ out =>
      out.val.take 29 = a.val.take 29 ∧
      native (out.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++ Spec.be 1 tag.val ++ Spec.be 4 leaf.val ∧
      native (out.val.take 42) = p ++ Spec.adrs l t tag.val leaf.val ⦄ := by
  apply WP.spec_mono (set_domain_spec a _ _)
  intro out ho
  have one : Spec.be 1 tag.val = [UInt8.ofBitVec (UScalar.cast .U8 tag).bv] := by
    simp [Spec.be, List.range_succ]
    rfl
  have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
  have cons (x : U8) (y : List U8) : native (x :: y) = UInt8.ofBitVec x.bv :: native y := rfl
  simp [ho, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, app, cons, be32, Spec.adrs,one,ha]
  with_unfolding_all rfl

theorem encoding_address (a : hash.HashContext) (leaf : U32) (p : Bytes) (l t : Nat)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    hash.HashContext.set_domain a wots.WOTS_ENCODING leaf ⦃ out =>
      native (out.val.take 42) = p ++ Spec.adrs l t Spec.ENCODING leaf.val ⦄ := by
  apply WP.spec_mono (domain_address a wots.WOTS_ENCODING leaf p l t ha)
  intro out ho
  rw [show Spec.ENCODING = wots.WOTS_ENCODING.val by with_unfolding_all rfl]
  exact ho.2.2

/-- With the layer prefix established, the Rust signer propagates an exhausted
    search and leaves its entire output slice intact. -/
theorem wots_exhausted (a : hash.HashContext) (seed : Block 32#usize) (leaf : U32)
    (m : Block 20#usize) (output : Slice U8) (limit : U64) (hl : limit.val ≤ 2^32)
    (p : Bytes) (l t : Nat)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t)
    (h : run (Spec.wotsCounter p l t leaf.val (native m.val) limit.val 0) = none) :
    wots.sign a seed leaf m output limit ⦃ out =>
      out.1 = none ∧ out.2.2 = output ⦄ := by
  unfold wots.sign
  step with encoding_address a leaf p l t ha as ⟨addr,haddr⟩
  step with find_encoding addr m limit hl p l t leaf.val haddr as ⟨o,_,ho,_⟩
  rw [h] at ho
  rw [Option.map_eq_none_iff.mp ho]
  simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch, WP.spec_ok,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end V160.Source

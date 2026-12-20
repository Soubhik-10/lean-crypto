module
public import LeanSphincs.Counter
import all LeanSphincs.Hash

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak
set_option maxHeartbeats 1800000
local notation "Node" => Block 20#usize

theorem set_position (a : hash.HashContext) (level index : U32) :
    hash.HashContext.set_position a level index ⦃ out =>
      out.val.take 34 = a.val.take 34 ∧
      native (out.val.take 42) = native (a.val.take 34) ++ Spec.be 4 level.val ++ Spec.be 4 index.val ⦄ := by
  unfold hash.HashContext.set_position
  simp only [hash.PREFIX_BYTES, params.NODE_BYTES]
  step*
  rw [← be32, ← be32]
  simp_all [native, core.num.U32.to_be_bytes, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

private theorem parent_input (a : hash.HashContext) (node sibling : Node) (right : Bool) :
    hash.HashContext.parent_input a node sibling right ⦃ out =>
      out.1.val = a.val.take 42 ++ (if right then sibling.val ++ node.val else node.val ++ sibling.val) ∧
      out.2.val.take 42 = a.val.take 42 ⦄ := by
  unfold hash.HashContext.parent_input
  cases right <;>
    simp only [hash.NODE_INPUT_BYTES, hash.PREFIX_BYTES, params.NODE_BYTES,
      Bool.false_eq_true, ite_true, ite_false, bind_ok] <;> step*
  all_goals simp_all [List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

theorem hash_parent (a : hash.HashContext) (node sibling : Node) (right : Bool)
    (p adr : Bytes) (ha : native (a.val.take 42) = p ++ adr) :
    hash.HashContext.hash_parent a node sibling right ⦃ out =>
      native out.1.val = run (Spec.th p adr (if right then native sibling.val ++ native node.val
        else native node.val ++ native sibling.val)) ∧ out.2.val.take 42 = a.val.take 42 ⦄ := by
  unfold hash.HashContext.hash_parent
  simp only [alloy_primitives.utils.keccak256_uncached, Shared0T.Insts.CoreConvertAsRef.as_ref,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref]
  step with parent_input as ⟨input,addr,hin,had⟩
  step with truncate_spec as ⟨val,hv⟩
  refine ⟨?_,had⟩
  have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
  rw [hv, show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
    fun ys => by simp [native], keccak_input, run_th]
  simp only [Slice.from_val, hin, app, ha]
  cases right <;> simp [app, th, valueBytes]

end V160.Source

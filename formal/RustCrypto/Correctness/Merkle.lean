module
public import RustCrypto.Tree.Build.Levels
public import RustCrypto.Tree.Build.Coverage
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.BuildRoot

theorem hash_length (P a x : Bytes) : (tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 P a x).length = 18 := by
  simp [tweakableHash,keccak,Functor.map,valueBytes,LeanVM.Protocol.KeccakHash.digestBytes,
    LeanVM.Protocol.KeccakHash.wordBytes,List.length_flatMap]

theorem fields_length (fields : List Bytes) (size : Nat) (hw : ∀ x ∈ fields, x.length = size) :
    fields.flatten.length = size * fields.length := by
  induction fields with
  | nil => simp
  | cons x xs ih =>
    simp only [List.flatten_cons,List.length_append,List.length_cons,Nat.mul_succ]
    rw [hw x (by simp),ih (by intro y hy; exact hw y (by simp [hy])),Nat.add_comm]

/-- Fixed-size signature fields survive concatenation and release chunk decoding. -/
theorem chunks_flatten (fields : List Bytes) (size : Nat) (hs : 0 < size)
    (hw : ∀ x ∈ fields, x.length = size) : Sphincs.chunks fields.flatten size = fields := by
  have hlen := fields_length fields size hw
  have hc : (fields.flatten.length + size - 1)/size = fields.length := by
    rw [hlen,show size * fields.length + size - 1 = size * fields.length + (size-1) by omega,
      Nat.mul_add_div hs,Nat.div_eq_of_lt (by omega),Nat.add_zero]
  unfold Sphincs.chunks
  rw [hc]
  clear hc hlen
  apply List.ext_getElem
  · simp
  · intro i _ hi
    simp only [List.getElem_map,List.getElem_range]
    induction fields generalizing i with
    | nil => simp at hi
    | cons x xs ih =>
      have hx := hw x (List.mem_cons_self ..)
      cases i with
      | zero => simp [hx]
      | succ i =>
        simp only [List.flatten_cons,List.drop_append,Nat.mul_succ,hx,Nat.add_sub_cancel_right,
          List.drop_eq_nil_iff.mpr (show x.length ≤ size*i+size by omega),List.nil_append,List.getElem_cons_succ]
        apply ih (by intro y hy; exact hw y (List.mem_cons_of_mem _ hy)) i
        simpa using hi

/-- A leaf and its sibling at each level climb to their canonical Merkle ancestor. -/
theorem climb_path (leaf : Nat → Bytes) (parent : Nat → Nat → Bytes → Bytes) (index height : Nat) :
    climb (m := Id) parent (leaf index) index ((List.range height).map
      (fun z => merkleNode leaf parent z (siblingIndex index z))) =
      merkleNode leaf parent height (index/2^height) := by
  induction height with
  | zero => simp [climb,merkleNode]
  | succ z ih =>
    let i := index/2^z
    have hpar : index/2^(z+1) = i/2 := by rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
    have hd : (i ^^^ 1) / 2 = i / 2 := by simp [Nat.xor_div_two]
    have hm : (i ^^^ 1) % 2 = 1 ↔ i % 2 ≠ 1 := by simp; omega
    unfold climb at ih ⊢
    rw [List.range_succ,List.map_append,List.zipIdx_append,List.foldlM_append]
    simp only [List.map_cons,List.map_nil,List.length_map,List.length_range,Nat.zero_add,List.zipIdx_cons,
      List.zipIdx_nil,List.foldlM_cons,List.foldlM_nil,Bind.bind,Pure.pure,merkleNode,hpar,siblingIndex]
    change parent (z+1) (i/2) (if i%2=0 then _ else _) = _
    by_cases h : i%2=0
    · have hi : i = 2*(i/2) := by omega
      have hs : i ^^^ 1 = 2*(i/2)+1 := by omega
      simp only [h,ite_true,show index/2^z = i from rfl,hs]
      rw [←hi]
      exact congrArg (fun v => parent (z+1) (i/2) (v ++ merkleNode leaf parent z (i+1))) ih
    · have hi : i = 2*(i/2)+1 := by omega
      have hs : i ^^^ 1 = 2*(i/2) := by omega
      simp only [h,ite_false,show index/2^z = i from rfl,hs]
      rw [←hi]
      exact congrArg (fun v => parent (z+1) (i/2) (merkleNode leaf parent z (2*(i/2)) ++ v)) ih

end RustCrypto.CanonicalCorrectness

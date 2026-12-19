module

@[expose] public section
namespace LeanCrypto.Merkle

variable {Node Input : Type} (leaf : Nat → Node) (join : Node → Node → Input)
  (parent : Nat → Nat → Input → Node)

def node : Nat → Nat → Node
  | 0, i => leaf i
  | h+1, i => parent (h+1) i (join (node h (2*i)) (node h (2*i+1)))

def siblingIndex (target level : Nat) : Nat := (target/2^level) ^^^ 1

theorem sibling_in_range (height level target : Nat) (hl : level < height) (ht : target < 2^height) :
    siblingIndex target level < 2^(height-level) := by
  apply Nat.xor_lt_two_pow
  · apply (Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _)).2
    rw [← Nat.pow_add, Nat.sub_add_cancel (by omega)]
    exact ht
  · have h := Nat.pow_le_pow_right (n := 2) (by decide) (show 1 ≤ height-level by omega)
    omega

def climb (value : Node) (index : Nat) (path : List Node) : Node :=
  path.zipIdx.foldlM (m := Id) (fun v (sibling, z) =>
    parent (z+1) (index / 2^(z+1))
      (if index / 2^z % 2 = 0 then join v sibling else join sibling v)) value

/-- A leaf and its sibling at each level climb to their canonical Merkle ancestor. -/
theorem climb_path (index height : Nat) :
    climb join parent (leaf index) index ((List.range height).map
      (fun z => node leaf join parent z (siblingIndex index z))) =
      node leaf join parent height (index/2^height) := by
  induction height with
  | zero => simp [climb,node,Pure.pure]
  | succ z ih =>
    let i := index/2^z
    have hpar : index/2^(z+1) = i/2 := by rw [Nat.pow_succ,←Nat.div_div_eq_div_mul]
    have hd : (i ^^^ 1) / 2 = i / 2 := by simp [Nat.xor_div_two]
    have hm : (i ^^^ 1) % 2 = 1 ↔ i % 2 ≠ 1 := by simp
    unfold climb at ih ⊢
    rw [List.range_succ,List.map_append,List.zipIdx_append,List.foldlM_append]
    simp only [List.map_cons,List.map_nil,List.length_map,List.length_range,Nat.zero_add,List.zipIdx_cons,
      List.zipIdx_nil,List.foldlM_cons,List.foldlM_nil,Bind.bind,Pure.pure,node,hpar,siblingIndex]
    change parent (z+1) (i/2) (if i%2=0 then _ else _) = _
    by_cases h : i%2=0
    · have hi : i = 2*(i/2) := by omega
      have hs : i ^^^ 1 = 2*(i/2)+1 := by omega
      simp only [h,ite_true,show index/2^z = i from rfl,hs]
      rw [←hi]
      exact congrArg (fun v => parent (z+1) (i/2) (join v (node leaf join parent z (i+1)))) ih
    · have hi : i = 2*(i/2)+1 := by omega
      have hs : i ^^^ 1 = 2*(i/2) := by omega
      simp only [h,ite_false,show index/2^z = i from rfl,hs]
      rw [←hi]
      exact congrArg (fun v => parent (z+1) (i/2) (join (node leaf join parent z (2*(i/2))) v)) ih

end LeanCrypto.Merkle

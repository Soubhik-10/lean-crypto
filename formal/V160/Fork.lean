module
public import LeanSphincs.Standalone
import all LeanSphincs.Standalone
import all V160.Roots
import LeanCrypto.Merkle

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
open LeanCrypto.Merkle (siblingIndex)
attribute [local irreducible] run keccak Spec.th Spec.merkle Spec.wotsPk
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
local notation "Node" => Block 20#usize

def forkWord (n : Nat) : U32 := ⟨BitVec.ofNat 32 n⟩

private theorem forkWord_val (n : Nat) (hn : n < 32) : (forkWord n).val = n := by
  change n % 2^32 = n
  exact Nat.mod_eq_of_lt (by omega)

/-- The split point is an endpoint. The two children cannot both own a
    writable slot. Their contents concatenate to the incoming slice. -/
theorem fork_partition (buf : Slice Node) (right : Prop) [Decidable right] :
    let leftPath := if right then Slice.new Node else buf
    let rightPath := if right then buf else Slice.new Node
    let cut := if right then 0 else buf.val.length
    leftPath.val = buf.val.take cut ∧ rightPath.val = buf.val.drop cut ∧
      leftPath.val ++ rightPath.val = buf.val ∧
      (leftPath.val = [] ∨ rightPath.val = []) := by
  by_cases r : right <;> simp [r]

/-- Semantics of the two fork levels. Both children start with the same
    address value. The left child returns the caller's context, and the
    right child's local copy is discarded. The result pair is ordered
    independently of which child completes first. -/
noncomputable def fork (seed : Block 32#usize) (target : U32) :
    Nat → Nat → hash.HashContext → Slice Node → Result (Node × hash.HashContext × Slice Node)
  | 0, i, a, buf => do
    let ((node,_),addr,_,path) ← tree.build_subtree a seed .Xmss (3#u32,forkWord i) target buf
    ok (node,addr,path)
  | k+1, i, a, buf => do
    let child := k+3
    let right := target.val / 2^child % 2 ≠ 0
    let (l,addr,lp) ← fork seed target k (2*i) a (if right then Slice.new Node else buf)
    let (r,_,rp) ← fork seed target k (2*i+1) a (if right then buf else Slice.new Node)
    let path := (if right then rp else lp).setAtNat child (if right then l else r)
    let (node,next) ← tree.tree_parent addr .Xmss (forkWord (child+1)) (forkWord i) l r
    ok (node,next,path)

noncomputable def fork_xmss (a : hash.HashContext) (seed : Block 32#usize)
    (h target : U32) (buf : Slice Node) := fork seed target (h.val-3) 0 a buf

private theorem descendant (target j : Nat) (ht : target < 32) (hj : j < 3) :
    siblingIndex target j / 2^(3-j) = target / 2^3 := by
  exact (show ∀ x : Fin 32, ∀ y : Fin 3,
    siblingIndex x.val y.val / 2^(3-y.val) = x.val / 2^3 by decide) ⟨target,ht⟩ ⟨j,hj⟩

private theorem fork_nodes (seed : Block 32#usize) (target : U32) (ht : target.val < 32)
    (value : Nat → Nat → Bytes) (frame : hash.HashContext → Prop)
    (hleaf : ∀ (a : hash.HashContext) (i : U32), i.val < 32 → frame a →
      tree.tree_leaf a seed .Xmss i ⦃ out =>
        native out.1.1.val = value 0 i.val ∧ frame out.2.1 ∧ out.2.2 = .Xmss ∧ True ⦄)
    (hparent : ∀ (a : hash.HashContext) (z : Nat) (h i : U32) (left right : Node),
      z < 5 → h.val = z+1 → i.val < 2^(5-(z+1)) → frame a →
      native left.val = value z (2*i.val) → native right.val = value z (2*i.val+1) →
      tree.tree_parent a .Xmss h i left right ⦃ out =>
        native out.1.val = value (z+1) i.val ∧ frame out.2 ⦄)
    (k i : Nat) (a : hash.HashContext) (buf : Slice Node) (hk : k ≤ 2)
    (hi : i < 2^(2-k)) (ha : frame a)
    (active : buf.val.length ≠ 0 → target.val / 2^(k+3) = i) :
    fork seed target k i a buf ⦃ out =>
      native out.1.val = value (k+3) i ∧ frame out.2.1 ∧ out.2.2.val.length = buf.val.length ∧
      ∀ j < buf.val.length, j < k+3 → written value target.val j out.2.2 ⦄ := by
  induction k generalizing a i buf with
  | zero =>
    have wi := forkWord_val i (by norm_num at hi; omega)
    have base := subtree seed 5 (by decide) value (fun _ _ => True) frame (fun _ => .Xmss)
      hleaf hparent 3 a 3#u32 (forkWord i) target buf (by decide) rfl (by rw [wi]; exact hi) ha
    unfold fork
    step with base as ⟨pair,addr,kind,path,hv,hf,_,_,len,w⟩
    rcases pair with ⟨node,key⟩
    simp only [Aeneas.Std.uncurry,WP.spec_ok]
    refine ⟨hv.trans (by rw [wi]),hf,len,?_⟩
    intro j hj h
    exact w j hj (.inr ⟨h.le,by rw [descendant _ _ ht h,active (by omega),wi]⟩)
  | succ k ih =>
    have bound : 2^(2-k) = 2 * 2^(2-(k+1)) := by
      rw [show 2-k = 2-(k+1)+1 by omega,Nat.pow_succ']
    have half (nz : buf.val.length ≠ 0) : (target.val / 2^(k+3)) / 2 = i := by
      rw [Nat.div_div_eq_div_mul,← Nat.pow_succ]; exact active nz
    let right := target.val / 2^(k+3) % 2 ≠ 0
    have leftActive : (if right then Slice.new Node else buf).val.length ≠ 0 →
        target.val / 2^(k+3) = 2*i := by
      by_cases r : right
      · simp [r]
      · rw [ite_eq_right r]; intro h
        have := half h; unfold right at r; omega
    have rightActive : (if right then buf else Slice.new Node).val.length ≠ 0 →
        target.val / 2^(k+3) = 2*i+1 := by
      by_cases r : right
      · rw [ite_eq_left r]; intro h
        have := half h; unfold right at r; omega
      · simp [r]
    rw [fork]
    step with ih (2*i) a _ (by omega) (by omega) ha leftActive as ⟨left,addr,lp,hl,hal,lenl,wl⟩
    step with ih (2*i+1) a _ (by omega) (by omega) ha rightActive as ⟨rnode,other,rp,hr,_,lenr,wr⟩
    have small : 2^(2-(k+1)) ≤ 4 :=
      Nat.pow_le_pow_right (by decide) (by omega : 2-(k+1) ≤ 2)
    have wi := forkWord_val i (by omega)
    step with hparent addr (k+3) (forkWord (k+3+1)) (forkWord i) left rnode (by omega)
      (forkWord_val _ (by omega)) (by rw [wi,show 5-(k+3+1) = 2-(k+1) by omega]; exact hi) hal
      (by rw [wi]; exact hl) (by rw [wi]; exact hr) as ⟨parent,next,hv,hf⟩
    refine ⟨hv.trans (by rw [wi]),hf,?_,?_⟩
    · by_cases r : right
      · rw [ite_eq_left r] at lenr
        rw [Slice.setAtNat, Slice.from_val,List.length_set,ite_eq_left r,lenr]
      · rw [ite_eq_right r] at lenl
        rw [Slice.setAtNat, Slice.from_val,List.length_set,ite_eq_right r,lenl]
    intro j hj hj'
    have lower : (if right then rp else lp).val.length = buf.val.length ∧
        (j < k+3 → written value target.val j (if right then rp else lp)) := by
      by_cases r : right
      · rw [ite_eq_left r] at lenr wr ⊢
        exact ⟨lenr,wr j hj⟩
      · rw [ite_eq_right r] at lenl wl ⊢
        exact ⟨lenl,wl j hj⟩
    obtain ⟨len,w⟩ := lower
    unfold written
    rw [Slice.setAtNat,Slice.from_val,getElem!_pos _ _ (by rw [List.length_set,len]; exact hj),List.getElem_set]
    by_cases eq : k+3 = j
    · rw [ite_eq_left eq, ← eq]
      have h := half (by omega)
      have div : ((target.val / 2^(k+3)) ^^^ 1) / 2 = (target.val / 2^(k+3)) / 2 := by
        simp [Nat.xor_div_two]
      have odd : ((target.val / 2^(k+3)) ^^^ 1) % 2 = 1 ↔ target.val / 2^(k+3) % 2 ≠ 1 := by simp; omega
      by_cases r : right
      · rw [ite_eq_left r,hl,siblingIndex]
        unfold right at r
        congr 1; omega
      · rw [ite_eq_right r,hr,siblingIndex]
        unfold right at r
        congr 1; omega
    · rw [ite_eq_right eq,← getElem!_pos _ _ (by rw [len]; exact hj)]
      exact w (by omega)

/-- The same root, frame and ordered authentication bytes as `xmss_path`,
    with no assumption on the five original buffer entries. -/
theorem fork_xmss_path (a : hash.HashContext) (seed : Block 32#usize) (h target : U32)
    (buf : Slice Node) (p : Bytes) (l t : Nat) (hp : p.length = 20)
    (hh : h.val = 5) (ht : target.val < 2^h.val) (hb : buf.val.length ≤ h.val)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    fork_xmss a seed h target buf ⦃ out =>
      native out.1.val = ((xmss p (native seed.val) l t h.val).getD h.val []).getD 0 [] ∧
      out.2.1.val.take 29 = a.val.take 29 ∧ out.2.2.val.map (fun node => native node.val) =
        (path (xmss p (native seed.val) l t h.val) target.val h.val).take buf.val.length ⦄ := by
  unfold fork_xmss
  rw [hh] at ht hb ⊢
  let leaves := (List.range (2^5)).map fun j => run (Spec.wotsPk p (native seed.val) l t j)
  let f := Spec.treeNode p l t
  let value := LeanCrypto.Merkle.node (fun i => leaves.getD i []) (· ++ ·) (fun x y b => run (f x y b))
  have len : leaves.length = 2^5 := by simp [leaves]
  have node (z i : Nat) (hz : z ≤ 5) (hi : i < 2^(5-z)) :
      ((xmss p (native seed.val) l t 5).getD z []).getD i [] = value z i := by
    rw [xmss,get_row f leaves 5 z hz]
    apply row_node
    rw [row_len,len,← Nat.pow_sub_mul_pow 2 hz,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact hi
  have proof := fork_nodes seed target ht value (fun x => x.val.take 29 = a.val.take 29)
    (by
      intro addr i hi hf
      simp only [tree.tree_leaf,alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
      step with public_leaf addr seed i p l t hp (by rw [hf,ha]) as ⟨leaf,next,hn,hv⟩
      change native leaf.val = leaves.getD i.val [] ∧ _
      rw [read_at _ _ _ (by omega)]
      simp only [leaves,List.getElem_map,List.getElem_range,hv,hn,hf]
      trivial)
    (by
      intro addr z level i left right _ hl _ hf vl vr
      apply WP.spec_mono (xmss_parent a addr level i left right p l t ha hf)
      rintro out ⟨hv,keep⟩
      rw [hv,hl,vl,vr]
      exact ⟨rfl,keep⟩)
    2 0 a buf (by decide) (by decide) rfl (fun _ => Nat.div_eq_of_lt ht)
  apply WP.spec_mono proof
  rintro ⟨root,addr,out⟩ ⟨hv,haddr,size,w⟩
  dsimp only at hv haddr size w ⊢
  refine ⟨hv.trans (node 5 0 le_rfl (by decide)).symm,haddr,?_⟩
  apply List.ext_getElem
  · simp [size,path,Nat.min_eq_left hb]
  intro j hj _
  have keep : j < buf.val.length := by simpa only [List.length_map,size] using hj
  have hj' := keep.trans_le hb
  have bound := LeanCrypto.Merkle.sibling_in_range _ _ _ hj' ht
  have wrote := w j keep hj'
  rw [written,getElem!_pos out.val j (by omega)] at wrote
  simp only [List.getElem_map,List.getElem_take,path,List.getElem_range]
  exact wrote.trans (node _ _ hj'.le bound).symm

end V160.Source

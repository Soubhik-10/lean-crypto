module
public import LeanSphincs.Cache
public import LeanSphincs.PublicLeaf
import LeanSphincs.PublicKey
import LeanSphincs.Parent
import all LeanSphincs.Cache
import all LeanSphincs.Contracts
import all V160.Roots

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.keygen Spec.secrets
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Node" => Block 20#usize
local notation "Siblings" => Aeneas.Std.Array Node 10#usize

private def rightNodes (p s : Bytes) :=
  run (Spec.secrets p s 10 (Spec.adrs 2 0 Spec.SURROGATE))

private def rightStream (p s : Bytes) (i : Nat) : hash.SecretReader :=
  ⟨p ++ Spec.adrs 2 0 Spec.SURROGATE ++ s, 20*i⟩

private theorem take_right (p s : Bytes) (i : Nat) (hp : p.length = 20) (hs : s.length = 32)
    (hi : i < 10) :
    hash.SecretReader.take 20#usize (rightStream p s i) ⦃ out =>
      native out.1.val = (rightNodes p s).getD i [] ∧ out.2 = rightStream p s (i+1) ⦄ := by
  exact take_secret p s (Spec.adrs 2 0 Spec.SURROGATE) 10 i
    (by simp [hp, hs, Spec.adrs, Spec.be]) hi

private def foldRight (p s initial : Bytes) (i : Nat) : Bytes :=
  ((rightNodes p s).zipIdx.take i).foldl
    (fun acc x => run (Spec.treeNode p 2 0 (10 + x.2 + 1) 0 (acc ++ x.1))) initial

private theorem fold_next (p s initial : Bytes) (i : Nat) (hi : i < 10) :
    foldRight p s initial (i+1) = run (Spec.treeNode p 2 0 (10+i+1) 0
      (foldRight p s initial i ++ (rightNodes p s).getD i [])) := by
  have len : (rightNodes p s).length = 10 := (secrets_shape _ _ _ _).1
  have h : i < (rightNodes p s).zipIdx.length := by simpa [len] using hi
  unfold foldRight
  rw [List.take_succ_eq_append_getElem h, List.foldl_append, List.getElem_zipIdx, Nat.zero_add,
    read_at _ _ _ (by omega), List.foldl_cons, List.foldl_nil]

private def rightPrefix (p s : Bytes) (nodes : Siblings) (i : Nat) :=
  ∀ j < i, native (nodes[j]!).val = (rightNodes p s).getD j []

private theorem right_loop (a : hash.HashContext) (root : Node) (xs : Siblings) (p s : Bytes)
    (hp : p.length = 20) (hs : s.length = 32)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 2 ++ Spec.be 8 0 ++ Spec.be 1 Spec.TREE ++ Spec.be 4 0) :
    tree.top_root_loop a root (rightStream p s 0) xs 0#usize ⦃ out =>
      native out.2.1.val = foldRight p s (native root.val) 10 ∧
      rightPrefix p s out.2.2 10 ⦄ := by
  unfold tree.top_root_loop
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Node × hash.SecretReader × Siblings × Usize => 10-st.2.2.2.2.val)
    (fun (addr,v,r,n,i) => i.val ≤ 10 ∧ addr.val.take 34 = a.val.take 34 ∧
      r = rightStream p s i.val ∧ native v.val = foldRight p s (native root.val) i.val ∧
      rightPrefix p s n i.val)
  · rintro ⟨addr,v,r,n,i⟩ ⟨hi,had,hr,hv,hn⟩
    dsimp only at hi had hr hv hn ⊢
    subst r
    have len : n.to_slice.len = 10#usize := by apply UScalar.eq_of_val_eq; simp
    unfold tree.top_root_loop.body
    simp only [lift, bind_ok, len, alloy_primitives.bits.fixed.FixedBytes.new, params.KEPT_HEIGHT]
    by_cases go : i.val < 10
    · simp only [ite_eq_left (show i < 10#usize by scalar_tac)]
      step with take_right p s i.val hp hs go as ⟨sibling,reader,hb,hr⟩
      step as ⟨nodes, hu⟩
      step as ⟨z,hz⟩
      step as ⟨level,hl⟩
      have hh : (UScalar.cast .U32 level).val = 10+i.val+1 := by
        simp only [UScalar.cast_val_eq]
        scalar_tac
      step with set_position as ⟨ctx,hctx,had'⟩
      rw [had,ha,hh] at had'
      simp only [List.append_assoc] at had'
      step as ⟨child,hchild⟩
      have he : child = sibling := by
        rw [hu] at hchild
        simpa [Aeneas.Std.Array.set_val_eq, List.getElem_set_self] using hchild
      step with hash_parent ctx v child false p _ had' as ⟨parent,addr',hparent,ha'⟩
      step as ⟨j,hj⟩
      have hpre := congrArg (List.take 34) ha'
      simp only [List.take_take, Nat.min_eq_left (by decide : 34 ≤ 42)] at hpre
      refine ⟨by omega, hpre.trans (hctx.trans had), by rw [hj,hr], ?_, ?_, by omega⟩
      · rw [hj, fold_next _ _ _ _ go, ← hv, hparent, he, hb]
        simp only [Spec.treeNode, Spec.adrs, List.append_assoc, Bool.false_eq_true, ite_false]
      · intro k hk
        rw [hu]
        by_cases eq : i.val = k
        · rw [Aeneas.Std.Array.getElem!_Nat_set_eq _ _ _ _ ⟨eq, by simp; omega⟩, ← eq]
          exact hb
        · rw [Aeneas.Std.Array.getElem!_Nat_set_ne _ _ _ _ eq]
          exact hn k (by omega)
    · simp only [ite_eq_right (show ¬i < 10#usize by scalar_tac), WP.spec_ok]
      rw [show i.val = 10 by omega] at hv hn
      exact ⟨hv, hn⟩
  · exact ⟨by decide, rfl, rfl, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

/-- The ten translated SHAKE reads include a block boundary in the seventh
    sibling. Rust stores every right sibling and climbs from level 10 to 20. -/
theorem top_root (a : hash.HashContext) (seed : Block 32#usize) (root : Node)
    (p : Bytes) (hp : p.length = 20)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 2 ++ Spec.be 8 0) :
    tree.top_root a seed root ⦃ out =>
      let xs := run (Spec.secrets p (native seed.val) 10 (Spec.adrs 2 0 Spec.SURROGATE))
      out.1.2.val.map (fun b => native b.val) = xs ∧
      native out.1.1.val = xs.zipIdx.foldl
        (fun v x => run (Spec.treeNode p 2 0 (10 + x.2 + 1) 0 (v ++ x.1))) (native root.val) ⦄ := by
  unfold tree.top_root
  step with domain_address a _ _ p 2 0 ha as ⟨addr,hpre,_,hfull⟩
  step with hash_context_secrets_spec as ⟨reader,hr⟩
  have hstream : reader = rightStream p (native seed.val) 0 := by
    rw [hr, List.map_append]
    change Implementation.Shake256.finalize (native (addr.val.take 42) ++ native seed.val) = _
    rw [hfull]
    rfl
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, bind_ok, hstream]
  step with domain_address addr _ _ p 2 0 (by rw [hpre,ha]) as ⟨ctx,_,h34,_⟩
  rw [show tree.HYPERTREE.val = Spec.TREE by with_unfolding_all rfl] at h34
  step with right_loop ctx root _ p (native seed.val) hp (by simp [native]) h34 as
    ⟨_,value,nodes,hv,hn⟩
  have len : (rightNodes p (native seed.val)).length = 10 := (secrets_shape _ _ _ _).1
  constructor
  · apply List.ext_getElem
    · change _ = (rightNodes p (native seed.val)).length
      simp [len]
    · intro j hj hj'
      rw [List.getElem_map]
      have he := hn j (by simpa using hj)
      rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by scalar_tac), rightNodes, read_at _ _ _ hj'] at he
      exact he
  · unfold foldRight at hv
    rw [List.take_of_length_le (by simp [len])] at hv
    exact hv

private theorem finish_top (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (a : hash.HashContext) (root : Node)
    (ha : native (a.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0)
    (hr : native root.val = (sk.kept.getD 10 []).getD 0 []) :
    tree.top_root a seed root ⦃ out =>
      out.1.2.val.map (fun b => native b.val) = sk.surrogates ∧ native out.1.1.val = sk.root ⦄ := by
  have hx : sk.surrogates =
      run (Spec.secrets sk.P (native seed.val) 10 (Spec.adrs 2 0 Spec.SURROGATE)) := by
    rw [← hk, Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure]
  have hp : sk.P.length = 20 := by
    rw [← hk, Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure, List.length_take, shake_length]
    rfl
  have htop := keygen_top (native seed.val)
  rw [hk] at htop
  apply WP.spec_mono (top_root a seed root sk.P hp ha)
  intro out ho
  simpa only [← hx,hr,← htop.2.2.2.2] using ho

/-- Isolate the recursive kept-subtree builder. The standalone API expands
    the seed, sets layer two and tree zero, folds the upper ten levels, and
    returns the reference public key in seed-then-root order. -/
theorem standalone_key (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (hxmss : ∀ a : hash.HashContext, native (a.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0 →
      tree.build_xmss a seed 10#u32 0#u32 (Aeneas.Std.Array.empty Node).to_slice ⦃ out =>
        native out.1.val = (sk.kept.getD 10 []).getD 0 [] ∧ out.2.1.val.take 29 = a.val.take 29 ⦄) :
    signing.key_gen seed ⦃ key => native key.val = sk.P ++ sk.root ⦄ := by
  unfold signing.key_gen
  step with expand_key as ⟨p,_,hp,_⟩
  rw [hk] at hp
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, Array.Insts.ZeroizeZeroize.zeroize, bind_ok, params.NODE_BYTES,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨s,back,_,_,hb⟩
  step as ⟨s2,hs⟩
  step with context_new_spec as ⟨addr,ha⟩
  have prefixBytes : (back s2).val.take 20 = p.val := by
    rw [hb, hs]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  step with set_tree as ⟨ctx,hctx⟩
  have haddr : native (ctx.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0 := by
    rw [hctx]
    simp [ha, prefixBytes, hp]
  simp only [lift, Aeneas.Std.Array.to_slice_mut, bind_ok, params.KEPT_HEIGHT]
  rw [show UScalar.cast .U32 10#usize = 10#u32 by
    apply UScalar.eq_of_val_eq
    simp only [UScalar.cast_val_eq]
    scalar_tac]
  step with hxmss ctx haddr as ⟨node,next,_,hn,hnext⟩
  step with finish_top seed sk hk next node (by rw [hnext,haddr]) hn as ⟨root,_,_,_,hr⟩
  step as ⟨s4,restore,_,_,hrest⟩
  step as ⟨s6,hbytes⟩
  have finalBytes : (restore s6).val = p.val ++ root.val := by
    simp [hrest, hbytes, List.setSlice!, prefixBytes, List.drop_of_length_le]
  simp only [finalBytes, ← hp, ← hr, native, List.map_append]

local notation "Heap" => Aeneas.Std.Array Node 2048#usize

/-- All heap rows through height h, before slot one is replaced by the full root. -/
def keptRows (sk : Spec.SecretKey) (nodes : Heap) (h : Nat) : Prop :=
  ∀ z ≤ h, ∀ j < 2^(10-z),
    native (nodes[2^(10-z)+j]!).val = (sk.kept.getD z []).getD j []

/-- Each translated leaf write populates the next heap slot without
    disturbing the prefix. -/
private theorem leaf_row (a : hash.HashContext) (seed : Block 32#usize) (sk : Spec.SecretKey)
    (nodes : Heap) (ha : native (a.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk) :
    tree.TopTree.new_loop0 a seed nodes 0#usize ⦃ out =>
      out.1.val.take 29 = a.val.take 29 ∧ keptRows sk out.2 0 ⦄ := by
  unfold tree.TopTree.new_loop0
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Heap × Usize => 1024-st.2.2.val)
    (fun (addr,n,i) => i.val ≤ 1024 ∧ addr.val.take 29 = a.val.take 29 ∧
      ∀ j < i.val, native (n[1024+j]!).val = (sk.kept.getD 0 []).getD j [])
  · rintro ⟨addr,n,i⟩ ⟨hi,had,hn⟩
    dsimp only at hi had hn ⊢
    unfold tree.TopTree.new_loop0.body
    step with top_leaves_spec as ⟨limit,hm⟩
    rw [hm]
    by_cases go : i.val < 1024
    · simp only [ite_eq_left (show i < 1024#usize by scalar_tac), lift, bind_ok]
      have hc : (UScalar.cast .U32 i).val = i.val := by scalar_tac
      step with kept_leaf seed sk hk addr (UScalar.cast .U32 i) (by rw [hc]; exact go) (by rw [had,ha]) as
        ⟨leaf,next,hnext,hv⟩
      step as ⟨slot,hs⟩
      step as ⟨updated,hu⟩
      step as ⟨j,hj⟩
      refine ⟨by omega,hnext.trans had,?_,by omega⟩
      intro k hk
      rw [hu]
      by_cases he : k = i.val
      · rw [Aeneas.Std.Array.getElem!_Nat_set_eq n slot (1024+k) leaf ⟨by omega,by simp; omega⟩, he, ← hc]
        exact hv
      · rw [Aeneas.Std.Array.getElem!_Nat_set_ne n slot (1024+k) leaf (by omega)]
        exact hn k (by omega)
    · simp only [ite_eq_right (show ¬i < 1024#usize by scalar_tac), WP.spec_ok]
      refine ⟨had, ?_⟩
      intro z hz k hk
      obtain rfl : z = 0 := by omega
      exact hn k (by change k < 1024 at hk; omega)
  · exact ⟨by decide, rfl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

private theorem kept_parent (sk : Spec.SecretKey) (hk : TopKey sk) (z j : Nat)
    (hz : z < 10) (hj : j < 2^(10-(z+1))) :
    (sk.kept.getD (z+1) []).getD j [] = run (Spec.treeNode sk.P 2 0 (z+1) j
      ((sk.kept.getD z []).getD (2*j) [] ++ (sk.kept.getD z []).getD (2*j+1) [])) := by
  rw [hk.2.1, xmss, get_row _ _ 10 (z+1) (by omega), get_row _ _ 10 z (by omega), row]
  have size : 2^10 / 2^z / 2 = 2^(10-(z+1)) := by
    rw [Nat.div_div_eq_div_mul, ← Nat.pow_succ, ← Nat.pow_sub_mul_pow 2 (show z+1 ≤ 10 by omega),
      Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
  rw [read_at _ _ _ (by simpa only [List.length_map, List.length_range, row_len, size] using hj),
    List.getElem_map, List.getElem_range]

private theorem double_width (z : Nat) (hz : z < 10) :
    2^(10-z) = 2 * 2^(10-(z+1)) := by
  rw [show 10-z = 10-(z+1)+1 by omega, Nat.pow_succ']

/-- Writing one row reads only the previous row. The write is below every
    completed row, and the index advances past the new parent. -/
private theorem parent_row (a : hash.HashContext) (nodes : Heap) (sk : Spec.SecretKey)
    (hk : TopKey sk) (w height : Usize) (z : Nat) (hz : z < 10)
    (hh : height.val = z+1) (hw : w.val = 2^(10-(z+1)))
    (ha : native (a.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0)
    (hl : keptRows sk nodes z) :
    tree.TopTree.new_loop1_loop0 a nodes w height 0#usize ⦃ out =>
      out.1.val.take 29 = a.val.take 29 ∧ keptRows sk out.2 (z+1) ⦄ := by
  have small : w.val ≤ 512 := by
    rw [hw]
    exact Nat.pow_le_pow_right (by decide : 0 < 2) (show 10-(z+1) ≤ 9 by omega)
  have rowSize : 2^(10-z) = 2*w.val := by rw [hw, double_width z hz]
  unfold tree.TopTree.new_loop1_loop0
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Heap × Usize => w.val-st.2.2.val)
    (fun (addr,n,i) => i.val ≤ w.val ∧ addr.val.take 29 = a.val.take 29 ∧ keptRows sk n z ∧
      ∀ j < i.val, native (n[w.val+j]!).val = (sk.kept.getD (z+1) []).getD j [])
  · rintro ⟨addr,n,i⟩ ⟨hi,had,lower,doneRows⟩
    dsimp only at hi had lower doneRows ⊢
    unfold tree.TopTree.new_loop1_loop0.body
    by_cases go : i.val < w.val
    · simp only [ite_eq_left (show i < w by scalar_tac), lift, bind_ok]
      step as ⟨slot,hslot⟩
      step with domain_address addr _ _ sk.P 2 0 (by rw [had,ha]) as ⟨dom,hpre,hdom,_⟩
      step with set_position as ⟨ctx,hctx,had'⟩
      have hc : (UScalar.cast .U32 height).val = z+1 := by scalar_tac
      have hj : (UScalar.cast .U32 i).val = i.val := by scalar_tac
      rw [hdom,hc,hj,show tree.HYPERTREE.val = Spec.TREE by with_unfolding_all rfl] at had'
      simp only [List.append_assoc] at had'
      step as ⟨x,hx⟩
      step as ⟨left,hleft⟩
      step as ⟨y,hy⟩
      step as ⟨right,hright⟩
      have lh : native left.val = (sk.kept.getD z []).getD (2*i.val) [] := by
        have he : left = n[2^(10-z)+2*i.val]! := by
          rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by scalar_tac)]
          simpa only [show x.val = 2^(10-z)+2*i.val by scalar_tac] using hleft
        rw [he,lower z (by omega) _ (by omega)]
      have rh : native right.val = (sk.kept.getD z []).getD (2*i.val+1) [] := by
        have he : right = n[2^(10-z)+(2*i.val+1)]! := by
          rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ _ (by scalar_tac)]
          simpa only [show y.val = 2^(10-z)+(2*i.val+1) by scalar_tac] using hright
        rw [he,lower z (by omega) _ (by omega)]
      step with hash_parent ctx left right false sk.P _ had' as ⟨parent,addr',hparent,ha'⟩
      step as ⟨updated,hu⟩
      step as ⟨j,hnext⟩
      have keep := congrArg (List.take 29) ha'
      have keep' := congrArg (List.take 29) hctx
      simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 42)] at keep
      simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 34)] at keep'
      refine ⟨by omega,keep.trans (keep'.trans (hpre.trans had)),?_,?_,by omega⟩
      · intro l hl' k hk'
        have far : 2^(10-z) ≤ 2^(10-l) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega)
        rw [hu, Aeneas.Std.Array.getElem!_Nat_set_ne n slot _ parent (by omega)]
        exact lower l hl' k hk'
      · intro k hk'
        rw [hu]
        by_cases he : k = i.val
        · rw [Aeneas.Std.Array.getElem!_Nat_set_eq n slot (w.val+k) parent ⟨by omega, by simp; omega⟩,
            he, kept_parent sk hk z i.val hz (by omega), hparent,lh,rh]
          simp only [Spec.treeNode, Spec.adrs, List.append_assoc, Bool.false_eq_true, ite_false]
        · rw [Aeneas.Std.Array.getElem!_Nat_set_ne n slot (w.val+k) parent (by omega)]
          exact doneRows k (by omega)
    · simp only [ite_eq_right (show ¬i < w by scalar_tac), WP.spec_ok]
      refine ⟨had,?_⟩
      intro l hl' k hk'
      by_cases eq : l = z+1
      · subst l
        rw [← hw]
        exact doneRows k (by omega)
      · exact lower l (by omega) k hk'
  · exact ⟨by scalar_tac, rfl, hl, fun _ h => False.elim (Nat.not_lt_zero _ h)⟩

private theorem all_rows (a : hash.HashContext) (nodes : Heap) (sk : Spec.SecretKey)
    (hk : TopKey sk) (ha : native (a.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0)
    (hl : keptRows sk nodes 0) :
    tree.TopTree.new_loop1 a nodes 512#usize 0#usize ⦃ out =>
      out.1.val.take 29 = a.val.take 29 ∧ keptRows sk out.2 10 ⦄ := by
  unfold tree.TopTree.new_loop1
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Heap × Usize × Usize => 10-st.2.2.2.val)
    (fun (addr,n,w,h) => h.val ≤ 10 ∧ addr.val.take 29 = a.val.take 29 ∧
      keptRows sk n h.val ∧ (h.val < 10 → w.val = 2^(10-(h.val+1))))
  · rintro ⟨addr,n,w,h⟩ ⟨hh,had,lower,hw⟩
    dsimp only at hh had lower hw ⊢
    unfold tree.TopTree.new_loop1.body
    simp only [params.KEPT_HEIGHT]
    by_cases go : h.val < 10
    · simp only [ite_eq_left (show h < 10#usize by scalar_tac)]
      step as ⟨next,hnext⟩
      step with parent_row addr n sk hk w next h.val go hnext (hw go) (by rw [had,ha]) lower as
        ⟨addr',n',ha',hn'⟩
      have hbits := System.Platform.le_numBits
      step as ⟨width,hwidth⟩
      refine ⟨by omega, ha'.trans had, by rw [hnext]; exact hn', ?_, by omega⟩
      intro small
      have hd : width.val = w.val / 2 := by
        norm_num [Nat.shiftRight_eq_div_pow] at hwidth
        scalar_tac
      rw [hd,hw go,← hnext,double_width _ small,Nat.mul_div_cancel_left _ (by decide)]
    · simp only [ite_eq_right (show ¬h < 10#usize by scalar_tac), WP.spec_ok]
      exact ⟨had,by rwa [show h.val = 10 by omega] at lower⟩
  · exact ⟨by decide,rfl,hl,fun _ => rfl⟩

/-- The translated constructor fills all leaves and the ten internal rows
    of the kept tree. Replacing slot one by the full root
    preserves every path slot. -/
theorem build_top_cache (a : hash.HashContext) (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (ha : native (a.val.take 20) = sk.P) :
    tree.TopTree.new a seed ⦃ out =>
      CacheMatches out.1 sk ∧ native (out.1.nodes.val[1]!).val = sk.root ⦄ := by
  unfold tree.TopTree.new
  simp only [lift, bind_ok, Aeneas.Std.Array.to_slice, Slice.len]
  step as ⟨last,hl⟩
  simp [Slice.from_val, params.LAYER_HEIGHTS, Aeneas.Std.Array.make] at hl
  have layer : (UScalar.cast .U32 last).val = 2 := by scalar_tac
  step with set_tree as ⟨addr,haddr⟩
  rw [ha,layer] at haddr
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, bind_ok]
  step with leaf_row addr seed sk _ haddr hk as ⟨ctx,leaves,hctx,hrow⟩
  step with top_leaves_spec as ⟨limit,hlm⟩
  rw [hlm]
  step as ⟨width,hw⟩
  rw [show width = 512#usize by scalar_tac]
  have top := keygen_top (native seed.val)
  rw [hk] at top
  step with all_rows ctx leaves sk top (by rw [hctx,haddr]) hrow as ⟨next,nodes,hnext,hrows⟩
  step as ⟨kept,hkept⟩
  have hr : native kept.val = (sk.kept.getD 10 []).getD 0 [] := by
    have he : kept = nodes[1]! := by simpa using hkept
    rw [he]
    exact hrows 10 (by decide) 0 (by decide)
  step with finish_top seed sk hk next kept (by rw [hnext,hctx,haddr]) hr as
    ⟨root,siblings,_,hs,hroot⟩
  step as ⟨updated,hu⟩
  refine ⟨⟨?_,hs⟩,?_⟩
  · intro z hz j hj
    have bound : 2 ≤ 2^(10-z) := Nat.pow_le_pow_right (by decide : 0 < 2) (show 1 ≤ 10-z by omega)
    rw [hu, ← Aeneas.Std.Array.getElem!_Nat_eq,
      Aeneas.Std.Array.getElem!_Nat_set_ne _ _ _ _ (by change 1 ≠ 2^(10-z)+j; omega)]
    exact hrows z (by omega) j hj
  · rw [hu, ← Aeneas.Std.Array.getElem!_Nat_eq,
      Aeneas.Std.Array.getElem!_Nat_set_eq nodes 1#usize 1 root ⟨rfl, by simp⟩]
    exact hroot

/-- The seed, serialized public key and every cached authentication path
    all correspond to the same key generation. -/
theorem prepared_keygen (seed : Block 32#usize) :
    signing.SigningKey.from_seed seed ⦃ key =>
      let keys := run (Spec.keygen (native seed.val) Spec.Profile.standard.b)
      key.seed = seed ∧ native key.public_key.val = keys.1 ∧ CacheMatches key.top keys.2 ⦄ := by
  dsimp only
  let keys := run (Spec.keygen (native seed.val) Spec.Profile.standard.b)
  have pk : keys.1 = keys.2.P ++ keys.2.root := by
    unfold keys
    rw [Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure]
  rw [pk]
  apply from_seed_cache seed keys.2 rfl (fun top => CacheMatches top keys.2)
  exact fun addr hp => build_top_cache addr seed keys.2 rfl hp

/-- The cached signer retains the original seed and its public bytes agree
    with reference key generation for every input seed. -/
theorem cached_keygen (seed : Block 32#usize) :
    signing.SigningKey.from_seed seed ⦃ key =>
      key.seed = seed ∧ native key.public_key.val =
        (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).1 ⦄ := by
  apply WP.spec_mono (prepared_keygen seed)
  exact fun _ h => ⟨h.1,h.2.1⟩

end V160.Source

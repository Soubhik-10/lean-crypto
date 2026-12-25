module
public import LeanSphincs.BuildTop
import all V160.Roots
import LeanCrypto.Merkle

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.keygen Spec.merkle Spec.wotsPk
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Node" => Block 20#usize

open LeanCrypto.Merkle (siblingIndex)

private theorem set_opt (xs : List α) (k : Nat) (v : Option α) :
    xs.set_opt k v = v.elim xs (xs.set k) := by
  induction xs generalizing k with
  | nil => cases v <;> simp
  | cons x xs ih => cases k <;> cases v <;> simp [ih]

private def written (value : Nat → Nat → Bytes) (target j : Nat) (buf : Slice Node) :=
  native (buf.val[j]!).val = value j (siblingIndex target j)

/-- The optional sibling write updates its own slot, preserving every slot
    already known to be correct. Key generation uses an empty buffer. -/
private theorem finish_node (addr : hash.HashContext) (kind : tree.TreeKind) (buf : Slice Node)
    (h i target : U32) (node selected : Node) (hh : h.val < 32)
    (value : Nat → Nat → Bytes) (hv : native node.val = value h.val i.val) :
    (do let shifted ← target >>> h
        let sibling ← lift (shifted ^^^ 1#u32)
        if i = sibling then
          let level ← lift (UScalar.cast .Usize h)
          let (entry, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Node) buf level
          match entry with
          | none => ok ((node, selected), addr, kind, back none)
          | some _ => ok ((node, selected), addr, kind, back (some node))
        else ok ((node, selected), addr, kind, buf)) ⦃ out =>
      out.1 = (node,selected) ∧ out.2.1 = addr ∧ out.2.2.1 = kind ∧
      out.2.2.2.val.length = buf.val.length ∧
      ∀ j < buf.val.length, written value target.val j buf ∨
        (j = h.val ∧ siblingIndex target.val j = i.val) → written value target.val j out.2.2.2 ⦄ := by
  step as ⟨shifted,hsh⟩
  step as ⟨sibling,hsib⟩
  have eq : sibling.val = siblingIndex target.val h.val := by
    rw [hsib,UScalar.val_xor,show (1#u32).val = 1 from rfl,hsh,Nat.shiftRight_eq_div_pow]
    rfl
  by_cases matchIndex : i = sibling
  · rw [ite_eq_left matchIndex]
    step as ⟨level,_⟩
    have hl : level.val = h.val := by scalar_tac
    simp only [Aeneas.Std.uncurry, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, bind_ok]
    cases curr : buf[level]? with
    | none =>
      have bound : buf.val.length ≤ level.val := by
        simpa only [Slice.getElem?_Usize_eq,List.getElem?_eq_none_iff] using curr
      simp only [WP.spec_ok,Slice.set_opt_val_eq,set_opt,Option.elim_none, written]
      exact ⟨trivial,trivial,trivial,trivial,fun j hj hj' => hj'.resolve_right (by omega)⟩
    | some _ =>
      simp only [WP.spec_ok, written,Slice.set_opt_val_eq,set_opt,Option.elim_some,hl,List.length_set]
      refine ⟨trivial,trivial,trivial,trivial,?_⟩
      intro j hj prev
      rw [getElem!_pos _ _ (by simpa using hj),List.getElem_set]
      by_cases same : h.val = j
      · rw [ite_eq_left same,← same,← eq,← matchIndex,hv]
      · rw [ite_eq_right same,← getElem!_pos buf.val j hj]
        exact prev.resolve_right (by omega)
  · rw [ite_eq_right matchIndex]
    simp only [WP.spec_ok]
    refine ⟨trivial,trivial,trivial,trivial,?_⟩
    intro j _ prev
    apply prev.resolve_right
    rintro ⟨rfl,he⟩
    exact matchIndex (UScalar.eq_of_val_eq (eq.trans he).symm)

/-- A subtree consumes the consecutive secrets of its leaves. A path slot
    belongs to the subtree when the sibling's ancestor has the given index. -/
private theorem subtree (seed : Block 32#usize) (height : Nat) (bound : height ≤ 10)
    (value : Nat → Nat → Bytes) (secret : Node → Nat → Prop)
    (frame : hash.HashContext → Prop) (kind : Nat → tree.TreeKind)
    (hleaf : ∀ (a : hash.HashContext) (i : U32), i.val < 2^height → frame a →
      tree.tree_leaf a seed (kind i.val) i ⦃ out =>
        native out.1.1.val = value 0 i.val ∧ frame out.2.1 ∧ out.2.2 = kind (i.val+1) ∧
          secret out.1.2 i.val ⦄)
    (hparent : ∀ (a : hash.HashContext) (z : Nat) (h i : U32) (left right : Node),
      z < height → h.val = z+1 → i.val < 2^(height-(z+1)) → frame a →
      native left.val = value z (2*i.val) → native right.val = value z (2*i.val+1) →
      tree.tree_parent a (kind ((i.val+1)*2^(z+1))) h i left right ⦃ out =>
        native out.1.val = value (z+1) i.val ∧ frame out.2 ⦄)
    (z : Nat) (a : hash.HashContext) (h i target : U32) (buf : Slice Node)
    (hz : z ≤ height) (hh : h.val = z) (hi : i.val < 2^(height-z)) (ha : frame a) :
    tree.build_subtree a seed (kind (i.val*2^z)) (h,i) target buf ⦃ out =>
      native out.1.1.val = value z i.val ∧ frame out.2.1 ∧ out.2.2.1 = kind ((i.val+1)*2^z) ∧
      (target.val / 2^z = i.val → secret out.1.2 target.val) ∧
      out.2.2.2.val.length = buf.val.length ∧
      ∀ j < buf.val.length, written value target.val j buf ∨
        (j ≤ z ∧ siblingIndex target.val j / 2^(z-j) = i.val) →
        written value target.val j out.2.2.2 ⦄ := by
  induction z generalizing a h i buf with
  | zero =>
    have zero : h = 0#u32 := by scalar_tac
    unfold tree.build_subtree
    simp only [Nat.pow_zero,Nat.mul_one,Nat.div_one,Aeneas.Std.uncurry,ite_eq_left zero,
      Aeneas.Std.bind_assoc]
    step with hleaf a i hi ha as ⟨res,hv,hn,hk,hs⟩
    rcases res with ⟨⟨leaf,key⟩,next,k⟩
    dsimp only at hv hn hk hs
    have choose : (if i = target then ok key else alloy_primitives.bits.fixed.FixedBytes.ZERO 20#usize)
        ⦃ selected => target.val = i.val → secret selected target.val ⦄ := by
      split
      · rename_i he
        subst i
        simp [WP.spec_ok,hs]
      · rename_i he
        simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,WP.spec_ok]
        exact fun eq => False.elim (he (UScalar.eq_of_val_eq eq.symm))
    step with choose as ⟨selected,hsel⟩
    apply WP.spec_mono (finish_node next k buf h i target leaf selected (by omega) value
      (by rw [hh,hv]))
    rintro out ⟨pair,addr,kind',len,w⟩
    rw [pair,addr,kind']
    refine ⟨hv,hn,hk,hsel,len,?_⟩
    simpa [hh] using w
  | succ z ih =>
    have nz : h ≠ 0#u32 := by scalar_tac
    unfold tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_right nz, Aeneas.Std.bind_assoc]
    have widths : 2^(height-z) = 2*2^(height-(z+1)) := by
      rw [show height-z = height-(z+1)+1 by omega, Nat.pow_succ']
    have small : 2^(height-(z+1)) ≤ 1024 :=
      Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : height-(z+1) ≤ 10)
    step as ⟨child,hc⟩
    step as ⟨li,hli⟩
    have start : i.val*2^(z+1) = li.val*2^z := by rw [hli,Nat.pow_succ]; ac_rfl
    rw [start]
    step with ih a child li buf (by omega) (by scalar_tac) (by omega) ha as
      ⟨lout,hl,hal,hkl,hsl,lenl,wl⟩
    rcases lout with ⟨⟨left,ls⟩,la,lk,lp⟩
    dsimp only at hl hal hkl hsl lenl wl
    rw [hkl]
    step as ⟨ri,hri⟩
    rw [← hri]
    step with ih la child ri lp (by omega) (by scalar_tac) (by omega) hal as
      ⟨rout,hr,har,hkr,hsr,lenr,wr⟩
    rcases rout with ⟨⟨right,rs⟩,ra,rk,rp⟩
    dsimp only at hr har hkr hsr lenr wr
    have stop : (ri.val+1)*2^z = (i.val+1)*2^(z+1) := by rw [hri,hli,Nat.pow_succ]; ring
    rw [hkr,stop]
    step with hparent ra z h i left right (by omega) hh hi har
      (by simpa only [hli, Nat.mul_comm] using hl)
      (by simpa only [hri, hli, Nat.mul_comm] using hr) as ⟨res,hv,hn⟩
    rcases res with ⟨parent,next⟩
    dsimp only at hv hn
    step as ⟨shifted,hshift⟩
    step as ⟨parity,hparity⟩
    have bit : parity.val = target.val / 2^z % 2 := by
      rw [hparity,UScalar.val_and,show (1#u32).val = 2^1-1 from rfl,
        Nat.and_two_pow_sub_one_eq_mod,hshift,Nat.shiftRight_eq_div_pow,show child.val = z by scalar_tac]
    have choose : (if parity = 0#u32 then ok ls else ok rs)
        ⦃ selected => target.val / 2^(z+1) = i.val → secret selected target.val ⦄ := by
      rw [Nat.pow_succ,← Nat.div_div_eq_div_mul]
      split
      · rename_i he
        rw [he,show (0#u32).val = 0 from rfl] at bit
        simp only [WP.spec_ok]
        exact fun _ => hsl (by omega)
      · rename_i he
        have ne : parity.val ≠ 0 := fun h => he (UScalar.eq_of_val_eq h)
        simp only [WP.spec_ok]
        exact fun _ => hsr (by omega)
    step with choose as ⟨selected,hsel⟩
    apply WP.spec_mono (finish_node next _ rp h i target parent selected (by omega) value
      (by rw [hh,hv]))
    rintro out ⟨pair,addr,kind',len,w⟩
    rw [pair,addr,kind']
    refine ⟨hv,hn,rfl,hsel,len.trans (lenr.trans lenl),?_⟩
    intro j hj prev
    apply w j (by omega)
    rcases prev with good | ⟨le,anc⟩
    · exact .inl (wr j (by omega) (.inl (wl j hj (.inl good))))
    · by_cases same : j = z+1
      · simp only [same,Nat.sub_self,Nat.pow_zero,Nat.div_one] at anc
        exact .inr ⟨same.trans hh.symm,by rw [same,anc]⟩
      · rw [show z+1-j = z-j+1 by omega,Nat.pow_succ,← Nat.div_div_eq_div_mul] at anc
        apply Or.inl
        apply wr j (by omega)
        by_cases r : siblingIndex target.val j / 2^(z-j) = ri.val
        · exact .inr ⟨by omega,r⟩
        · exact .inl (wl j hj (.inr ⟨by omega,by omega⟩))

/-- Both Rust tree kinds share the traversal. The leaf and parent contracts
    determine its Merkle function, and the FORS kind also carries a reader. -/
private theorem build_tree (a : hash.HashContext) (seed : Block 32#usize) (h target : U32)
    (buf : Slice Node) (f : Parent) (leaves : List Bytes)
    (secret : Node → Nat → Prop) (kind : Nat → tree.TreeKind)
    (hh : h.val ≤ 10) (ht : target.val < 2^h.val) (hb : buf.val.length ≤ h.val)
    (hlen : leaves.length = 2^h.val)
    (hleaf : ∀ (addr : hash.HashContext) (i : U32), i.val < 2^h.val → addr.val.take 29 = a.val.take 29 →
      tree.tree_leaf addr seed (kind i.val) i ⦃ out =>
        native out.1.1.val = leaves.getD i.val [] ∧ out.2.1.val.take 29 = a.val.take 29 ∧
        out.2.2 = kind (i.val+1) ∧ secret out.1.2 i.val ⦄)
    (hparent : ∀ (addr : hash.HashContext) (z : Nat) (level i : U32) (left right : Node),
      z < h.val → level.val = z+1 → i.val < 2^(h.val-(z+1)) → addr.val.take 29 = a.val.take 29 →
      tree.tree_parent addr (kind ((i.val+1)*2^(z+1))) level i left right ⦃ out =>
        native out.1.val = run (f (z+1) i.val (native left.val ++ native right.val)) ∧
        out.2.val.take 29 = a.val.take 29 ⦄) :
    tree.build_tree a seed (kind 0) h target buf ⦃ out =>
      native out.1.1.val = ((run (Spec.merkle f h.val leaves)).getD h.val []).getD 0 [] ∧
      out.2.1.val.take 29 = a.val.take 29 ∧ secret out.1.2 target.val ∧
      out.2.2.val.map (fun b => native b.val) =
        (path (run (Spec.merkle f h.val leaves)) target.val h.val).take buf.val.length ⦄ := by
  let value := LeanCrypto.Merkle.node (fun i => leaves.getD i []) (· ++ ·) (fun x y b => run (f x y b))
  have node (z i : Nat) (hz : z ≤ h.val) (hi : i < 2^(h.val-z)) :
      ((run (Spec.merkle f h.val leaves)).getD z []).getD i [] = value z i := by
    rw [get_row f leaves h.val z hz]
    apply row_node
    rw [row_len,hlen,← Nat.pow_sub_mul_pow 2 hz,Nat.mul_div_cancel _ (Nat.two_pow_pos _)]
    exact hi
  have proof := subtree seed h.val hh value secret (fun x => x.val.take 29 = a.val.take 29)
    kind hleaf (by
      intro addr z level i left right hz hl hi hf vl vr
      apply WP.spec_mono (hparent addr z level i left right hz hl hi hf)
      rintro out ⟨hv,ha⟩
      rw [hv,vl,vr]
      exact ⟨rfl,ha⟩)
    h.val a h 0#u32 target buf le_rfl rfl (by simp) rfl
  simp only [show (0#u32).val = 0 from rfl,Nat.zero_mul] at proof
  unfold tree.build_tree
  step with proof as ⟨pair,addr,_,out,hv,ha,_,hs,len,w⟩
  refine ⟨hv.trans (node _ _ le_rfl (by simp)).symm,ha,hs (Nat.div_eq_of_lt ht),?_⟩
  apply List.ext_getElem
  · simp [len,path,Nat.min_eq_left hb]
  intro j hj _
  have keep : j < buf.val.length := by simpa only [List.length_map,len] using hj
  have hj' := keep.trans_le hb
  have bound := LeanCrypto.Merkle.sibling_in_range _ _ _ hj' ht
  have written' := w j keep (.inr ⟨hj'.le,Nat.div_eq_of_lt bound⟩)
  rw [written, getElem!_pos out.val j (by omega)] at written'
  simp only [List.getElem_map,List.getElem_take,path,List.getElem_range]
  exact written'.trans (node _ _ hj'.le bound).symm

private theorem xmss_parent (a addr : hash.HashContext) (level i : U32) (left right : Node)
    (p : Bytes) (l t : Nat) (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t)
    (hf : addr.val.take 29 = a.val.take 29) :
    tree.tree_parent addr .Xmss level i left right ⦃ out =>
      native out.1.val = run (Spec.treeNode p l t level.val i.val (native left.val ++ native right.val)) ∧
      out.2.val.take 29 = a.val.take 29 ⦄ := by
  simp only [tree.tree_parent,Aeneas.Std.bind_assoc]
  step with domain_address addr _ _ p l t (by rw [hf,ha]) as ⟨dom,hpre,hdom,_⟩
  step with set_position as ⟨ctx,hctx,had⟩
  rw [hdom,show tree.HYPERTREE.val = Spec.TREE by with_unfolding_all rfl] at had
  simp only [List.append_assoc] at had
  apply WP.spec_mono (hash_parent ctx left right false p _ had)
  rintro ⟨parent,next⟩ ⟨hv,hnext⟩
  dsimp only at hv hnext ⊢
  constructor
  · rw [hv]
    simp only [Spec.treeNode,Spec.adrs,List.append_assoc,Bool.false_eq_true,ite_false]
  · have keep := congrArg (List.take 29) hnext
    have keep' := congrArg (List.take 29) hctx
    simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 42)] at keep
    simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 34)] at keep'
    exact keep.trans (keep'.trans (hpre.trans hf))

/-- The two lower layers use all five path slots. Standalone key generation
    consumes the same traversal on the kept height with an empty path. -/
theorem xmss_path (a : hash.HashContext) (seed : Block 32#usize) (h target : U32)
    (buf : Slice Node) (p : Bytes) (l t : Nat) (hp : p.length = 20)
    (hh : h.val ≤ 10) (ht : target.val < 2^h.val) (hb : buf.val.length ≤ h.val)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    tree.build_xmss a seed h target buf ⦃ out =>
      native out.1.val = ((xmss p (native seed.val) l t h.val).getD h.val []).getD 0 [] ∧
      out.2.1.val.take 29 = a.val.take 29 ∧ out.2.2.val.map (fun node => native node.val) =
        (path (xmss p (native seed.val) l t h.val) target.val h.val).take buf.val.length ⦄ := by
  let leaves := (List.range (2^h.val)).map fun j => run (Spec.wotsPk p (native seed.val) l t j)
  have len : leaves.length = 2^h.val := by simp [leaves]
  have proof := build_tree a seed h target buf (Spec.treeNode p l t) leaves
    (fun _ _ => True) (fun _ => .Xmss) hh ht hb len (by
      intro addr i hi hf
      simp only [tree.tree_leaf,alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
      step with public_leaf addr seed i p l t hp (by rw [hf,ha]) as ⟨leaf,next,hn,hv⟩
      rw [read_at _ _ _ (by omega)]
      simp only [leaves,List.getElem_map,List.getElem_range,hv,hn,hf]
      trivial) (by
      intro addr z level i left right hz hl hi hf
      rw [← hl]
      exact xmss_parent a addr level i left right p l t ha hf)
  unfold tree.build_xmss
  step with proof as ⟨pair,next,rest,hr,had,hw⟩
  rcases pair with ⟨value,_⟩
  simp only [Aeneas.Std.uncurry,WP.spec_ok]
  exact ⟨hr,had,hw⟩


/-- Deriving the public key without a cache agrees with the standard profile
    for every 32-byte seed, including all 40 encoded public bytes. -/
theorem standalone_keygen (seed : Block 32#usize) :
    signing.key_gen seed ⦃ pk => native pk.val =
        (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).1 ⦄ := by
  let keys := run (Spec.keygen (native seed.val) Spec.Profile.standard.b)
  have pk : keys.1 = keys.2.P ++ keys.2.root := by
    unfold keys
    rw [Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure]
  rw [pk]
  apply standalone_key seed keys.2 rfl
  intro addr hp
  have top := keygen_top (native seed.val)
  have eq : keys.2.S = native seed.val ∧ keys.2.P.length = 20 := by
    unfold keys
    rw [Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl,ite_eq_left (by decide : 10 < 20),
      run_bind,run_pure,List.length_take,shake_length]
    exact ⟨trivial,rfl⟩
  have kept : keys.2.kept = xmss keys.2.P (native seed.val) 2 0 10 := by rw [← eq.1]; exact top.2.1
  rw [kept]
  apply WP.spec_mono (xmss_path addr seed 10#u32 0#u32 _ keys.2.P 2 0 eq.2
    (by decide) (by decide) (by decide) hp)
  exact fun _ r => ⟨r.1,r.2.1⟩

end V160.Source

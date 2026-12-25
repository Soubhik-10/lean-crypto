module
public import LeanSphincs.Standalone
public import LeanSphincs.Index
import all LeanSphincs.Standalone
import all LeanSphincs.Index
import all LeanSphincs.Contracts
import all LeanSphincs.Hash
import all V160.Openings

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.keygen Spec.merkle Spec.secrets Spec.forsSign
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Node" => Block 20#usize
local notation "State" => alloy_primitives.utils.Keccak256

private theorem shifted_tree (c w : U32) (hc : c.val < 17) (hw : w.val ≤ 10) :
    c <<< w ⦃ x => x.val = 2^w.val*c.val ⦄ := by
  step as ⟨x,hx⟩
  have power : 2^w.val ≤ 1024 := Nat.pow_le_pow_right (by decide : 0 < 2) hw
  have bound : c.val*2^w.val < 2^32 :=
    lt_of_le_of_lt (Nat.mul_le_mul hc.le power) (by decide)
  have size : U32.size = 2^32 := by norm_num [U32.size,U32.numBits,UScalarTy.numBits]
  rw [hx,size,Nat.shiftLeft_eq,Nat.mod_eq_of_lt bound,Nat.mul_comm]

private theorem fors_position_bytes (a : hash.HashContext) (p : Bytes) (t : Nat)
    (k c level i : U32) (hi : i.val < 2^(10-level.val))
    (ha : native (a.val.take 34) = p ++ Spec.be 1 0 ++ Spec.be 8 t ++
      Spec.be 1 Spec.FORS_TREE ++ Spec.be 4 k.val)
    (shifted : U32) (hs : shifted.val = 2^(10-level.val)*c.val) :
    hash.HashContext.set_position a level (shifted ||| i) ⦃ ctx =>
      ctx.val.take 29 = a.val.take 29 ∧
      native (ctx.val.take 42) = p ++ Spec.adrs 0 t Spec.FORS_TREE k.val level.val
        (c.val*2^(10-level.val)+i.val) ⦄ := by
  apply WP.spec_mono (set_position _ _ _)
  rintro ctx ⟨pre,full⟩
  have h := congrArg (List.take 29) pre
  simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 34)] at h
  refine ⟨h,?_⟩
  rw [full,ha,UScalar.val_or,hs,← Nat.two_pow_add_eq_or_of_lt hi c.val,Nat.mul_comm]
  simp only [Spec.adrs,List.append_assoc]

/-- A FORS traversal consumes its SHAKE stream in leaf order and returns
    the selected secret followed by the ten authentication siblings. -/
private theorem fors_opening (a : hash.HashContext) (seed : Block 32#usize)
    (c k target : U32) (buf : Slice Node) (p : Bytes) (t : Nat)
    (hc : c.val < 17) (ht : target.val < 1024) (hb : buf.val.length = 10) (hp : p.length = 20)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 0 ++ Spec.be 8 t) :
    tree.build_tree a seed (.Fors c k
      ⟨p ++ Spec.adrs 0 t Spec.FORS_PRF k.val 0 (c.val*1024) ++ native seed.val,0⟩)
      10#u32 target buf ⦃ out =>
        (native out.1.1.val,native out.1.2.val ++ (out.2.2.val.map fun b => native b.val).flatten) =
          opening p (native seed.val) t k.val target.val c.val ∧
        out.2.1.val.take 29 = a.val.take 29 ∧ out.2.2.val.length = 10 ⦄ := by
  let adr := Spec.adrs 0 t Spec.FORS_PRF k.val 0 (c.val*1024)
  let keys := run (Spec.secrets p (native seed.val) 1024 adr)
  let f := Spec.forsNode p t k.val c.val
  let leaves := keys.zipIdx.map fun (x,j) => run (f 0 j x)
  let kind := fun i => tree.TreeKind.Fors c k ⟨p ++ adr ++ native seed.val,20*i⟩
  have len : keys.length = 1024 := (secrets_shape _ _ _ _).1
  have count : leaves.length = 1024 := by simp [leaves,len]
  have bytes : (p ++ adr ++ native seed.val).length = 74 := by
    simp [hp,adr,Spec.adrs,Spec.be,native]
  have proof := build_tree a seed 10#u32 target buf f leaves
    (fun key j => native key.val = keys.getD j []) kind (by decide) ht (by rw [hb]; decide) count (by
      intro addr i hi hf
      change i.val < 1024 at hi
      simp only [kind,tree.tree_leaf]
      step with take_secret p (native seed.val) adr 1024 i.val bytes hi as ⟨key,reader,hkey,hreader⟩
      simp only [alloy_primitives.bits.fixed.FixedBytes.new,bind_ok,params.FORS_HEIGHT]
      step with domain_address addr _ k p 0 t (by rw [hf,ha]) as ⟨dom,hpre,hdom,_⟩
      rw [show tree.FORS_TREE.val = Spec.FORS_TREE by with_unfolding_all rfl] at hdom
      step with shifted_tree c 10#u32 hc (by decide) as ⟨shifted,hs⟩
      simp only [lift,bind_ok]
      step with fors_position_bytes dom p t k c 0#u32 i hi hdom shifted hs as ⟨ctx,hctx,had⟩
      step with hash_node ctx key p _ had as ⟨leaf,next,hv,hn⟩
      have keep := congrArg (List.take 29) hn
      simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 42)] at keep
      refine ⟨?_,keep.trans (hctx.trans (hpre.trans hf)),by rw [hreader],hkey⟩
      have he : native key.val = keys.getD i.val [] := hkey
      rw [hv,he,read_at _ _ _ (by omega),read_at _ _ _ (by omega)]
      simp only [leaves,List.getElem_map,List.getElem_zipIdx,Nat.zero_add]
      rfl) (by
      intro addr z level i left right hz hl hi hf
      change z < 10 at hz
      change i.val < 2^(10-(z+1)) at hi
      simp only [kind,tree.tree_parent,Aeneas.Std.bind_assoc,params.FORS_HEIGHT]
      step with domain_address addr _ k p 0 t (by rw [hf,ha]) as ⟨dom,hpre,hdom,_⟩
      rw [show tree.FORS_TREE.val = Spec.FORS_TREE by with_unfolding_all rfl] at hdom
      step as ⟨w,hw⟩
      have width : w.val = 10-level.val := by scalar_tac
      step with shifted_tree c w hc (by omega) as ⟨shifted,hs⟩
      rw [width] at hs
      simp only [lift,bind_ok]
      step with fors_position_bytes dom p t k c level i (by rw [hl]; exact hi) hdom shifted hs
        as ⟨ctx,hctx,had⟩
      apply WP.spec_mono (hash_parent ctx left right false p _ had)
      rintro ⟨parent,next⟩ ⟨hv,hn⟩
      dsimp only at hv hn ⊢
      have keep := congrArg (List.take 29) hn
      simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 42)] at keep
      refine ⟨?_,keep.trans (hctx.trans (hpre.trans hf))⟩
      rw [hv,hl]
      rfl)
  apply WP.spec_mono proof
  rintro out ⟨root,haddr,key,siblings⟩
  rw [root,key,siblings,hb,List.take_of_length_le (by simp [path])]
  have length := congrArg List.length siblings
  simp only [List.length_map,hb,List.length_take,path,List.length_range] at length
  exact ⟨rfl,haddr,length⟩

private theorem finish_roots (p s : Bytes) (t k : Nat) (indices : List Nat) (roots buf : Bytes)
    (hs : let parts (x : Nat × Nat) := opening p s t k x.1 x.2
      (roots,buf) = indices.zipIdx.foldl
        (fun b x => (b.1 ++ (parts x).1,b.2 ++ (parts x).2)) (p ++ Spec.adrs 0 t Spec.FORS_ROOTS k,[])) :
    ((keccak roots).take 20,buf) = run (Spec.forsSign p s t k indices) := by
  let parts (x : Nat × Nat) := opening p s t k x.1 x.2
  have eq := fold_pairs parts indices.zipIdx [] []
  simp only [List.nil_append] at eq
  have fold := hs.trans (fold_pairs parts indices.zipIdx _ [])
  simp only [Prod.mk.injEq,List.nil_append] at fold
  rw [Spec.forsSign,run_bind,run_foldlM]
  simp only [run_bind,run_pure,run_mapM,List.append_assoc]
  refine Eq.trans ?_ (congrArg (fun y : Bytes × Bytes =>
    (run (Spec.th p (Spec.adrs 0 t Spec.FORS_ROOTS k) y.1),y.2)) eq.symm)
  rw [fold.1,fold.2,run_th]
  rfl

attribute [local irreducible] opening

private theorem opening_bytes : params.FORS_OPENING_BYTES ⦃ n => n.val = 220 ⦄ := by
  unfold params.FORS_OPENING_BYTES
  simp only [params.FORS_HEIGHT,params.NODE_BYTES]
  step*

private theorem sign_loop (a : hash.HashContext) (seed : Block 32#usize)
    (d : Block 32#usize) (k : U32) (out : Slice U8) (acc : State) (p : Bytes) (t : Nat)
    (hp : p.length = 20) (ho : out.val.length = 3740)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 0 ++ Spec.be 8 t) :
    let indices := base2b (native d.val) 10 17
    let parts (x : Nat × Nat) := opening p (native seed.val) t k.val x.1 x.2
    let fold := fun (b : Bytes × Bytes) x => (b.1 ++ (parts x).1, b.2 ++ (parts x).2)
    fors.sign_loop a seed d k out acc 0#usize ⦃ r =>
      r.1.val.take 29 = a.val.take 29 ∧
      (native r.2.2,native r.2.1.val) = indices.zipIdx.foldl fold (native acc,[]) ⦄ := by
  intro indices parts fold
  have nidx : indices.length = 17 := by simp [indices,base2b]
  unfold fors.sign_loop
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Slice U8 × State × Usize => 17 - st.2.2.2.val)
    (fun (addr,buf,roots,j) => j.val ≤ 17 ∧ addr.val.take 29 = a.val.take 29 ∧ buf.val.length = 3740 ∧
      (native roots,native (buf.val.take (220*j.val))) =
        (indices.zipIdx.take j.val).foldl fold (native acc,[]))
  · rintro ⟨addr,buf,roots,j⟩ ⟨hj,haddr,hbuf,done⟩
    dsimp only at hj haddr hbuf done ⊢
    unfold fors.sign_loop.body
    simp only [params.FORS_TREES,params.FORS_HEIGHT]
    by_cases go : j.val < 17
    · simp only [ite_eq_left (show j < 17#usize by scalar_tac)]
      step*
      have loc : «at».val = j.val*10/8 := by scalar_tac
      have off : i9.val = 14-j.val*10%8 := by scalar_tac
      have mask : i12.val = 2^10-1 := by scalar_tac
      have word : field.val = 65536*i1.val + 256*i3.val + i5.val := by
        have h := word32 0#u8 i1 i3 i5
        simp only [show (0#u8).val = 0 from rfl,Nat.mul_zero,Nat.zero_add] at h
        rw [← h]
        exact congrArg BitVec.toNat field_post
      have pos : selected.val = indices[j.val]! := by
        unfold indices native
        rw [selected_post,UScalar.val_and,mask,Nat.and_two_pow_sub_one_eq_mod,
          i10_post,word,Nat.shiftRight_eq_div_pow,off,fors_field d j.val go]
        rw [i1_post,i3_post,i5_post,← getElem!_pos d.val «at».val (by scalar_tac),
          ← getElem!_pos d.val i2.val (by scalar_tac),← getElem!_pos d.val i4.val (by scalar_tac),
          i2_post,i4_post,loc]
      have small : selected.val < 1024 := by
        rw [selected_post,UScalar.val_and,mask,Nat.and_two_pow_sub_one_eq_mod]
        exact Nat.mod_lt _ (by decide)
      simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
      step with domain_address addr _ k p 0 t (by rw [haddr,ha]) as ⟨dom,hpre,hdom,_⟩
      step as ⟨c,hc⟩
      have cj : c.val = j.val := by scalar_tac
      step with shifted_tree c 10#u32 (by omega) (by decide) as ⟨shifted,hs⟩
      step with set_position as ⟨ctx,hctx,hinput⟩
      have keep := congrArg (List.take 29) hctx
      simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 34),hpre,haddr] at keep
      step with hash_context_secrets_spec as ⟨r,hr⟩
      have stream : r = (⟨p ++ Spec.adrs 0 t Spec.FORS_PRF k.val 0 (c.val*1024) ++
          native seed.val,0⟩ : hash.SecretReader) := by
        rw [hr,List.map_append]
        change Implementation.Shake256.finalize (native (ctx.val.take 42) ++ native seed.val) = _
        rw [hinput,hdom,hs,Nat.mul_comm]
        simp only [Spec.adrs,List.append_assoc,Implementation.Shake256.finalize]
        rfl
      step as ⟨c',hc'⟩
      rw [stream,show c' = c from hc'.trans hc.symm]
      step as ⟨s,restore,hs',hrest⟩
      step with fors_opening ctx seed c k selected s p t (by omega) small
        (by rw [hs']; simp) hp (by rw [keep,ha]) as ⟨pair,next,path',he,hnext,hpath⟩
      rcases pair with ⟨root,key⟩
      dsimp only at he ⊢
      step with opening_bytes as ⟨size,hsize⟩
      step as ⟨start,hstart⟩
      step as ⟨j',hj'⟩
      step as ⟨last,hlast⟩
      step as ⟨openingBuf,back,_,hop,hback⟩
      rw [hsize] at hstart hlast
      have openingLen : openingBuf.val.length = 220 := by change openingBuf.length = 220; omega
      simp only [params.NODE_BYTES,alloy_primitives.bits.fixed.FixedBytes.as_slice,bind_ok]
      step as ⟨front,joinFront,_,hfront,hjoinFront⟩
      step as ⟨copy,hcopy⟩
      · simpa using hfront
      have frontVal : (joinFront copy).val = key.val ++ openingBuf.val.drop 20 := by
        simp [hjoinFront,hcopy,List.setSlice!,openingLen,Aeneas.Std.Array.to_slice]
      step as ⟨backPart,joinBack,_,hpart,hjoinBack⟩
      · simp [frontVal,openingLen]
      step with write_path (restore path') backPart 10 (by decide)
        (by change backPart.length = 200; rw [hpart]; simp [frontVal,openingLen]) as ⟨written,hw⟩
      simp only [alloy_primitives.utils.Keccak256.update,
        alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
      step*
      have bytes : native written.val = (path'.val.map fun b => native b.val).flatten := by
        rw [hw,hrest,Aeneas.Std.Array.from_slice_val _ _ hpath,List.take_of_length_le (by omega)]
        rw [native,List.map_flatMap,List.flatMap_def]
        rfl
      rw [← bytes] at he
      have len := (opening_ok p (native seed.val) t k.val selected.val c.val small).1
      rw [← he] at len
      have writtenLen : written.val.length = 200 := by
        simp [native] at len
        omega
      have contents : (joinBack written).val = key.val ++ written.val := by
        rw [hjoinBack,frontVal]
        simp [List.setSlice!,writtenLen,openingLen,List.take_of_length_le,List.drop_of_length_le]
      have partLen : (joinBack written).val.length = 220 := by simp [contents,writtenLen]
      have prefixLen : 220*j'.val = (buf.val.take start.val ++ (joinBack written).val).length := by
        simp only [List.length_append,List.length_take,partLen,hbuf]
        omega
      have prefixVal : (back (joinBack written)).val.take (220*j'.val) =
          buf.val.take (220*j.val) ++ (joinBack written).val := by
        rw [prefixLen,hback]
        simp only [Slice.setSlice!,List.setSlice!,Slice.from_val]
        rw [Nat.min_eq_left (show (joinBack written).val.length ≤ buf.val.length-start.val by omega),
          List.take_length,List.take_left,hstart,Nat.mul_comm j.val]
      refine ⟨by omega,hnext.trans keep,?_,?_,by omega⟩
      · simp [hback,List.setSlice!,hbuf,partLen]
        omega
      · have app (xs ys : List U8) : native (xs ++ ys) = native xs ++ native ys := List.map_append
        have inRange : j.val < indices.length := by omega
        rw [pos,cj,getElem!_pos indices j.val inRange] at he
        rw [prefixVal,contents,app,app,app,show root.to_slice.val = root.val by simp [Aeneas.Std.Array.to_slice],
          hj',List.take_succ_eq_append_getElem (by simp [nidx,go]),List.foldl_append,List.foldl_cons,
          List.foldl_nil,← done,List.getElem_zipIdx,Nat.zero_add]
        unfold fold parts
        rw [← he]
    · simp only [ite_eq_right (show ¬ j < 17#usize by scalar_tac),WP.spec_ok]
      rw [show j.val = 17 by omega, List.take_of_length_le (by omega),
        List.take_of_length_le (by simp [nidx])] at done
      exact ⟨haddr,done⟩
  · exact ⟨by decide,rfl,ho,by simp [native]⟩

/-- Scalar FORS signs all seventeen digest positions, absorbing the computed
    roots in order and writing the exact 3,740 reference opening bytes. -/
theorem sign_fors (a : hash.HashContext) (seed : Block 32#usize) (d : Block 32#usize)
    (k : U32) (out : Slice U8) (p : Bytes) (t : Nat) (hp : p.length = 20)
    (ho : out.val.length = 3740)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 0 ++ Spec.be 8 t) :
    fors.sign a seed d k out ⦃ result =>
      (native result.1.val,native result.2.2.val) =
        run (Spec.forsSign p (native seed.val) t k.val (base2b (native d.val) 10 17)) ∧
      result.2.1.val.take 29 = a.val.take 29 ⦄ := by
  unfold fors.sign
  step with domain_address a _ k p 0 t ha as ⟨pk,hpk,_,hfull⟩
  rw [show fors.FORS_PUBLIC_KEY.val = Spec.FORS_ROOTS by with_unfolding_all rfl] at hfull
  step with accumulator as ⟨acc,hacc⟩
  step with sign_loop pk seed d k out acc p t hp ho (by rw [hpk,ha]) as
    ⟨addr,buf,roots,haddr,hfold⟩
  simp only [alloy_primitives.utils.Keccak256.finalize,bind_ok]
  step with truncate_spec as ⟨v,hv⟩
  refine ⟨?_,haddr.trans hpk⟩
  rw [hv,show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
    fun ys => by simp [native],keccak_input]
  rw [hacc,hfull] at hfold
  exact finish_roots p (native seed.val) t k.val (base2b (native d.val) 10 17)
    (native roots) (native buf.val) hfold

end V160.Source

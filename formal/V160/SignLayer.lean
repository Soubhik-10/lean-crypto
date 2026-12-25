module
public import LeanSphincs.Signer
public import LeanSphincs.SignWots
public import LeanSphincs.Exhaustion
public import LeanSphincs.Standalone
import all LeanSphincs.Exhaustion
import all LeanSphincs.Cache
import Mathlib.Tactic.IntervalCases

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.wotsSign Spec.position Spec.merkle Spec.wotsPk
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

local notation "Node" => Block 20#usize

private theorem serialized_length (nodes : List Node) :
    (nodes.flatMap fun x => x.val).length = 20 * nodes.length := by
  induction nodes with
  | nil => simp
  | cons x xs ih => simp [ih,Nat.mul_add,Nat.add_comm]

private theorem append_layer (buf output chunk tail : List U8) (off last : Nat)
    (hs : last ≤ buf.length) (ho : output.length = 804 + tail.length)
    (hh : last = off + output.length) (hc : chunk.length = 804) :
    native ((buf.setSlice! off ((chunk ++ output.drop 804).setSlice! 804 tail)).take last) =
      native (buf.take off) ++ (native chunk ++ native tail) := by
  have part : (chunk ++ output.drop 804).setSlice! 804 tail = chunk ++ tail := by
    have eq : (output.drop 804).length = tail.length := by simp [ho]
    simp [List.setSlice!,hc,eq,List.drop_of_length_le]
  have size : (buf.take off ++ (chunk ++ tail)).length = last := by simp [hc]; omega
  have room : (chunk ++ tail).length ≤ buf.length - off := by simp [hc]; omega
  rw [part,List.setSlice!,Nat.min_eq_left room,List.take_length,← size,List.take_left]
  simp only [native,List.map_append]

theorem sign_layer (seed : Block 32#usize) (limit : U64) (top : tree.TopTree)
    (a : hash.HashContext) (index : U64) (buf : Block 6772#usize) (node : Node)
    (off stage : Usize) (idx : Nat) (sk : Spec.SecretKey) (sig root : Bytes)
    (hsk : sk.S = native seed.val) (hb : sk.b = 10) (hp : native (a.val.take 20) = sk.P)
    (htop : CacheMatches top sk) (hidx : (Spec.position idx 2).2 < 1024)
    (hs : stage.val < 3) (hl : limit.val = 2^32)
    (ho : off.val = 3760 + stage.val * 904)
    (hi : index.val = idx / 2^(Spec.LAYERS.take stage.val).sum)
    (hsig : run (Spec.signLayer sk idx stage.val (native node.val)) = some (sig,root)) :
    signing.sign_prepared_loop.body seed limit top a index buf node off stage ⦃ out =>
      match out with
      | .done _ => False
      | .cont (addr,tr,b,n,last,j) =>
        native (addr.val.take 20) = sk.P ∧ tr.val = (Spec.position idx stage.val).1 ∧
        native (b.val.take last.val) = native (buf.val.take off.val) ++ sig ∧
        (stage.val < 2 → native n.val = root) ∧
        last.val = off.val + 804 + 20 * Spec.LAYERS.getD stage.val 0 ∧ j.val = stage.val + 1 ⦄ := by
  have plen : sk.P.length = 20 := by rw [← hp]; simp [native]
  have hrun : stage < Slice.len (Aeneas.Std.Array.to_slice params.LAYER_HEIGHTS) := by
    simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val]
    scalar_tac
  unfold signing.sign_prepared_loop.body
  simp only [lift,bind_ok,ite_eq_left hrun]
  step as ⟨height,hh⟩
  have he : height = params.LAYER_HEIGHTS.val[stage.val]! := by
    rw [getElem!_pos _ stage.val (by scalar_tac)]
    exact hh
  step with layer_position index idx stage hs hi height he as ⟨leaf,tr,hheight,hleaf,htr⟩
  step with set_tree as ⟨addr,haddr⟩
  have sc : (UScalar.cast .U32 stage).val = stage.val := by scalar_tac
  rw [sc,htr,hp] at haddr
  have hc : (UScalar.cast .Usize height).val = height.val := by
    rw [UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt (by have hp := System.Platform.numBits_eq; cases hp <;> scalar_tac)
  simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨size,hsize⟩
  step with wots_size as ⟨sz,hsz⟩
  rw [hsz]
  step as ⟨len,hlen⟩
  step as ⟨last,hlast⟩
  step as ⟨output,restore,houtput,houtputLen,hrestore⟩
  step as ⟨w,restoreWots,hw,hwl,hwback⟩
  · change 804 ≤ output.length
    omega
  simp only [Spec.signLayer,run_bind] at hsig
  cases hwots : run (Spec.wotsSign sk.P sk.S stage.val (Spec.position idx stage.val).1
      (Spec.position idx stage.val).2 (native node.val)) with
  | none => simp only [hwots,run_pure] at hsig; contradiction
  | some ws =>
    rw [hwots] at hsig
    rw [← hleaf,hsk] at hwots
    step with sign_wots addr seed leaf node w limit hl sk.P _ _ plen (by exact hwl) haddr ws hwots
      as ⟨status,ctx,chunk,hstatus,hctx,hchunk⟩
    rw [hstatus]
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      alloy_primitives.bits.fixed.FixedBytes.ZERO, Slice.len, Aeneas.Std.Array.to_slice]
    step as ⟨finalLayer,hfinal⟩
    have lastLayer : finalLayer.val = 2 := by simp [Slice.from_val] at hfinal; omega
    have wh : chunk.val.length = 804 := by
      have := (wots_roundtrip _ _ _ _ _ _ _ hwots).1
      rw [← hchunk] at this
      simpa [native] using this
    have hheight' : height.val = Spec.LAYERS.getD stage.val 0 := by
      rw [he, show params.LAYER_HEIGHTS.val = [5#u32,5#u32,20#u32] by with_unfolding_all rfl]
      exact (show ∀ z : Nat, z < 3 → ([5#u32,5#u32,20#u32][z]!).val = Spec.LAYERS.getD z 0 by
        intro z hz; interval_cases z <;> rfl) _ hs
    have keep : native (ctx.val.take 20) = sk.P := by
      have hd := congrArg (List.take 20) haddr
      rw [List.append_assoc,take_field plen] at hd
      have hpre := congrArg (List.take 20) hctx
      simp only [List.take_take, Nat.min_eq_left (by decide : 20 ≤ 29)] at hpre
      rw [hpre]
      simpa [native,List.take_take] using hd
    have lenOut : output.val.length = 804 + height.val * 20 := by
      change output.val.length = last.val - off.val at houtputLen
      omega
    have bytes : (restoreWots chunk).val = chunk.val ++ output.val.drop 804 := by
      simp [hwback,List.setSlice!,wh,lenOut]
    have blen : (restoreWots chunk).val.length = 804 + height.val * 20 := by
      simp [bytes,wh,lenOut]
    split
    · rename_i atTop
      have st : stage.val = 2 := by rw [atTop,lastLayer]
      have ht : height.val = 20 := by rw [hheight',st]; rfl
      have htgt : leaf.val < 1024 := by rw [hleaf,st]; exact hidx
      step with cache_path top sk leaf htgt htop as ⟨nodes,hnodes⟩
      step as ⟨tail,back,_,htail,hback⟩
      step with write_path nodes tail 20 (by decide) (by rw [ht] at blen; scalar_tac) as ⟨written,hwritten⟩
      step as ⟨j,hj⟩
      refine ⟨keep,htr,?_,by omega,by omega,hj⟩
      have hlenW : written.val.length = 400 := by
        rw [hwritten,List.take_of_length_le (by simp)]
        rw [serialized_length]; simp
      have signed : native written.val =
          (path sk.kept leaf.val 10).flatten ++ sk.surrogates.flatten := by
        rw [hwritten,List.take_of_length_le (by simp),← List.flatten_append,← hnodes]
        rw [native,List.map_flatMap,List.flatMap_def]
        rfl
      have bound : last.val ≤ buf.val.length := by simp; omega
      rw [hrestore,hback,bytes,append_layer _ _ _ _ _ _ bound (by omega) (by omega) wh,hchunk,signed,hleaf]
      simp only [ite_eq_right (by omega : ¬stage.val < 2),run_pure,Option.some.injEq,Prod.mk.injEq] at hsig
      rw [← hsig.1,hb,List.append_assoc]
      rfl
    · rename_i low
      have st : stage.val < 2 := by scalar_tac
      have ht : height.val = 5 := by
        rw [hheight']
        exact (show ∀ z : Nat, z < 2 → Spec.LAYERS.getD z 0 = 5 by
          intro z hz; interval_cases z <;> rfl) _ st
      have htgt : leaf.val < 2^height.val := by
        rw [hleaf,hheight',Spec.position]
        exact Nat.mod_lt _ (by positivity)
      step as ⟨pair,htmp',htmp,hrest⟩
      rcases pair with ⟨tmp,restoreNodes⟩
      dsimp only at htmp' htmp hrest ⊢
      step with xmss_path ctx seed height leaf tmp sk.P stage.val (Spec.position idx stage.val).1 plen
        (by omega) htgt (by scalar_tac) (by rw [hctx,haddr]) as ⟨bundle,hr,haddr',hnodes⟩
      rcases bundle with ⟨rootNode,addr',nodes⟩
      dsimp only at hr haddr' hnodes ⊢
      step as ⟨tail,back,_,htail,hback⟩
      step with write_path (restoreNodes nodes) tail 5 (by decide) (by rw [ht] at blen; scalar_tac)
        as ⟨written,hwritten⟩
      step as ⟨j,hj⟩
      have hp' := congrArg (List.take 20) haddr'
      simp only [List.take_take,Nat.min_eq_left (by decide : 20 ≤ 29)] at hp'
      simp only [ite_eq_left st,run_bind,run_mapM,run_pure,Option.some.injEq,Prod.mk.injEq] at hsig
      refine ⟨by rw [hp',keep],htr,?_,?_,by omega,hj⟩
      · have htmpLen : tmp.val.length = height.val := htmp.trans hc
        rw [htmpLen,List.take_of_length_le (by simp [path])] at hnodes
        have nodesLen := congrArg List.length hnodes
        simp only [List.length_map,path,List.length_range,ht] at nodesLen
        have five : (restoreNodes nodes).val.take 5 = nodes.val := by
          rw [hrest]
          simp [List.setSlice!,nodesLen]
        rw [five] at hwritten
        have hlenW : written.val.length = 100 := by rw [hwritten,serialized_length,nodesLen]
        have signed : native written.val =
            (path (xmss sk.P (native seed.val) stage.val (Spec.position idx stage.val).1
              height.val) leaf.val height.val).flatten := by
          rw [hwritten,← hnodes,native,List.map_flatMap,List.flatMap_def]
          rfl
        have bound : last.val ≤ buf.val.length := by simp; omega
        rw [hrestore,hback,bytes,append_layer _ _ _ _ _ _ bound (by omega) (by omega) wh,hchunk,signed,
          hleaf,← hsig.1,hsk,hheight']
        rfl
      · intro _
        rw [hr,← hsig.2,hsk,hheight']
        rfl

private theorem layer_failure (sk : Spec.SecretKey) (idx j : Nat) (msg : Bytes)
    (h : run (Spec.signLayer sk idx j msg) = none) :
    run (Spec.wotsCounter sk.P j (Spec.position idx j).1 (Spec.position idx j).2
      msg Spec.ATTEMPTS 0) = none := by
  simp only [Spec.signLayer, Spec.wotsSign, run_bind] at h
  cases hc : run (Spec.wotsCounter sk.P j (Spec.position idx j).1 (Spec.position idx j).2
      msg Spec.ATTEMPTS 0) with
  | none => rfl
  | some pair =>
    rcases pair with ⟨c,d⟩
    simp only [hc,run_bind,run_mapM,run_pure] at h
    split at h <;> simp only [run_bind,run_mapM,run_pure] at h <;> contradiction

private theorem sign_remaining (seed : Block 32#usize) (limit : U64) (top : tree.TopTree)
    (idx : Nat) (sk : Spec.SecretKey)
    (hsk : sk.S = native seed.val) (hb : sk.b = 10)
    (htop : CacheMatches top sk) (hidx : (Spec.position idx 2).2 < 1024)
    (hl : limit.val = 2^32) (fuel : Nat)
    (a : hash.HashContext) (index : U64) (buf : Block 6772#usize) (node : Node)
    (off stage : Usize) (hp : native (a.val.take 20) = sk.P)
    (hs : stage.val + fuel = 3)
    (ho : off.val = if stage.val = 3 then 6772 else 3760 + stage.val * 904)
    (hi : index.val = idx / 2^(Spec.LAYERS.take stage.val).sum) :
    signing.sign_prepared_loop seed limit top a index buf node off stage ⦃ out =>
      signedBytes out = remaining sk idx stage.val fuel (native node.val) (native (buf.val.take off.val)) ⦄ := by
  induction fuel generalizing a index buf node off stage with
  | zero =>
    have stop : ¬ stage < Slice.len (Aeneas.Std.Array.to_slice params.LAYER_HEIGHTS) := by
      simp [Slice.len, Aeneas.Std.Array.to_slice, Slice.from_val]
      scalar_tac
    rw [signing.sign_prepared_loop,loop]
    simp only [signing.sign_prepared_loop.body,lift,bind_ok,ite_eq_right stop,WP.spec_ok,
      signedBytes,remaining,ho,ite_eq_left (by omega : stage.val = 3)]
    rw [List.take_of_length_le (by simp)]
  | succ fuel ih =>
    have more : stage.val < 3 := by omega
    rw [ite_eq_right (by omega : stage.val ≠ 3)] at ho
    rw [remaining]
    cases h : run (Spec.signLayer sk idx stage.val (native node.val)) with
    | none =>
      have failed := layer_failure sk idx stage.val (native node.val) h
      rw [← hp,← show limit.val = Spec.ATTEMPTS from hl] at failed
      apply WP.spec_mono (counter_exhausted seed limit top a index buf node off stage idx more
        (by omega) ho hi failed)
      rintro _ rfl
      have cast : UScalar.cast .U8 stage = (⟨BitVec.ofNat 8 stage.val⟩ : U8) := by
        apply UScalar.eq_of_val_eq
        rw [UScalar.cast_val_eq]
        rfl
      rw [cast]
      rfl
    | some pair =>
      rcases pair with ⟨sig,root⟩
      rw [signing.sign_prepared_loop,loop]
      apply WP.spec_bind (sign_layer seed limit top a index buf node off stage idx sk sig root
        hsk hb hp htop hidx more hl ho hi h)
      rintro (result | _) post
      case done => contradiction
      rcases result with ⟨addr,tr,b,n,last,j⟩
      dsimp only at post ⊢
      obtain ⟨ha,ht,hb',hn,hend,hj⟩ := post
      have hnext : last.val = if j.val = 3 then 6772 else 3760 + j.val * 904 := by
        rw [hend,ho,hj]
        generalize stage.val = k at more ⊢
        interval_cases k <;> rfl
      have htr : tr.val = idx / 2^(Spec.LAYERS.take j.val).sum := by
        rw [ht,hj,Spec.position,Nat.div_div_eq_div_mul]
        generalize stage.val = k at more ⊢
        interval_cases k <;> rfl
      apply WP.spec_mono (ih addr tr b n last j ha (by omega) hnext htr)
      intro out hout
      rw [hout,hb',hj]
      by_cases low : stage.val < 2
      · rw [hn low]
      · rw [show fuel = 0 by omega]
        rfl

/-- All three layers preserve the earlier prefix and report the exact layer on counter exhaustion. -/
theorem sign_layers (seed : Block 32#usize) (limit : U64) (top : tree.TopTree)
    (a : hash.HashContext) (index : U64) (buf : Block 6772#usize) (node : Node)
    (off : Usize) (sk : Spec.SecretKey) (hsk : sk.S = native seed.val) (hb : sk.b = 10)
    (hp : native (a.val.take 20) = sk.P) (htop : CacheMatches top sk)
    (hidx : (Spec.position index.val 2).2 < 1024) (hl : limit.val = 2^32) (ho : off.val = 3760) :
    signing.sign_prepared_loop seed limit top a index buf node off 0#usize ⦃ out =>
      signedBytes out = signLayers sk index.val (native node.val) (native (buf.val.take 3760)) ⦄ := by
  have result := sign_remaining seed limit top index.val sk hsk hb htop hidx hl 3 a index buf node
    off 0#usize hp rfl ho (by change index.val = index.val / 1; rw [Nat.div_one])
  rw [ho] at result
  exact result

end V160.Source

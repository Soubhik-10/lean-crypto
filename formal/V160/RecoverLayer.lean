module
public import LeanSphincs.Exhaustion
public import LeanSphincs.RecoverWots

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.chain Spec.position Spec.wotsPkFromSig
  Spec.verifyLayer Spec.climb
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
local notation "Node" => Block 20#usize

theorem split_blocks (n k : Nat) (s : Bytes) (h : s.length = n*k) :
    ∃ xs : List Bytes, Fixed n xs ∧ xs.length = k ∧ xs.flatten = s := by
  induction k generalizing s with
  | zero =>
    simp only [Nat.mul_zero, List.length_eq_zero_iff] at h
    exact ⟨[],by simp [Fixed],rfl,h.symm⟩
  | succ k ih =>
    rw [Nat.mul_succ] at h
    obtain ⟨xs,hx,hl,hflat⟩ := ih (s.drop n) (by rw [List.length_drop,h];omega)
    refine ⟨s.take n :: xs, ?_,by simp [hl],by simp [hflat]⟩
    intro x hmem
    rcases List.mem_cons.mp hmem with rfl | hm
    · simp [List.length_take,h]
    · exact hx x hm

/-- Both short layers and the top layer consume their own signature field.
    On success the next layer receives the unchanged public seed and shifted index. -/
theorem recover_layer (a : hash.HashContext) (s : Slice U8) (index : U64)
    (layer height : U32) (m : Node) (p sig rest : Bytes) (idx : Nat) (stage : Usize)
    (hp : native (a.val.take 20) = p) (hs : native s.val = sig ++ rest)
    (hl : sig.length = 804 + 20*height.val)
    (hj : stage.val < 3) (he : layer.val = stage.val)
    (hh : height = params.LAYER_HEIGHTS.val[stage.val]!)
    (hi : index.val = idx / 2^(Spec.LAYERS.take stage.val).sum) :
    verifier.recover_layer a s index layer height m ⦃ out =>
      out.1.map (fun v => native v.val) = run (Spec.verifyLayer p idx stage.val (native m.val) sig) ∧
      (out.1 ≠ none → native (out.2.1.val.take 20) = p ∧ native out.2.2.1.val = rest ∧
        out.2.2.2.val = (Spec.position idx stage.val).1) ⦄ := by
  let c := sig.take 4
  have hc : c.length = 4 := by simp [c,hl]; omega
  obtain ⟨xs,hx,hxl,hxf⟩ := split_blocks 20 40 ((sig.drop 4).take 800)
    (by simp [List.length_take,List.length_drop];omega)
  obtain ⟨ys,hy,hyl,hyf⟩ := split_blocks 20 height.val ((sig.drop 4).drop 800)
    (by rw [List.length_drop,List.length_drop];omega)
  have decomp : c ++ xs.flatten ++ ys.flatten = sig := by
    rw [hxf,hyf,List.append_assoc,List.take_append_drop,List.take_append_drop]
  have hw : (c ++ xs.flatten).length = 804 := by rw [List.length_append,hc,hx.length,hxl]
  rw [← decomp] at hs ⊢
  simp only [List.append_assoc] at hs
  unfold verifier.recover_layer
  step with layer_position index idx stage hj hi height hh as ⟨leaf,tr,_,hleaf,htr⟩
  step with set_tree as ⟨addr,ha⟩
  rw [hp,he,htr] at ha
  step with recover_wots addr s leaf m p _ _ ha c xs _ hc hx hxl hs as ⟨o,addr',r,ho,hrest⟩
  rw [hleaf] at ho
  simp only [Spec.verifyLayer, run_bind, show 4 + Spec.V * Spec.N = 804 from rfl,
    take_field hw, drop_field hw]
  rw [← ho]
  cases o with
  | none =>
    simp [core.option.Option.Insts.CoreOpsTry_traitTry.branch,WP.spec_ok,run_pure,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
  | some v =>
    obtain ⟨haddr,hr⟩ := hrest (by simp)
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,Option.map_some,
      run_map,show Spec.N = 20 from rfl,hy.decode (by decide)]
    step with domain_address addr' _ _ p stage.val (Spec.position idx stage.val).1
      (by rw [haddr,ha]) as ⟨ctx,hpre,h34,_⟩
    rw [show verifier.HYPERTREE.val = Spec.TREE by with_unfolding_all rfl] at h34
    simp only [List.append_assoc] at h34
    step with climb_path_bytes ctx r leaf height v p _ h34 ys rest hy hyl hr as
      ⟨o',addr'',r',ho',haddr',hr'⟩
    have keep := congrArg (List.take 20) haddr'
    have keep' := congrArg (List.take 20) (hpre.trans haddr)
    simp only [List.take_take,Nat.min_eq_left (by decide : 20 ≤ 34)] at keep
    simp only [List.take_take,Nat.min_eq_left (by decide : 20 ≤ 29)] at keep'
    refine ⟨?_,fun _ => ⟨?_,hr',htr⟩⟩
    · unfold Spec.treeNode
      simpa only [hleaf,Spec.adrs,List.append_assoc] using ho'
    · rw [keep,keep']
      have hd := congrArg (List.take 20) ha
      have hlen : p.length = 20 := by rw [← hp]; simp [native]
      rw [List.append_assoc,take_field hlen] at hd
      simpa [native,List.take_take] using hd

end V160.Source

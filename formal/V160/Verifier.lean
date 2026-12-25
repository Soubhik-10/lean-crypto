module
public import LeanSphincs.RecoverFors
public import LeanSphincs.Hash
public import V160.Roundtrip

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.position Spec.forsPkFromSig Spec.verifyLayer
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

private theorem recover_verdict (key msg : Block 40#usize) (s : Slice U8)
    (hs : s.val.length = 6772) :
    verifier.recover_root key msg s ⦃ out =>
      (out.any fun v => decide (v.val = key.val.drop 20)) =
        run (Spec.verify (native key.val) (native msg.val) (native s.val)) ⦄ := by
  let sig := native s.val
  let pk := native key.val
  let p := pk.take 20
  let body := sig.drop 20
  let field := body.take 3740
  let s0 := body.drop 3740
  let s1 := s0.drop 904
  let s2 := s1.drop 904
  have size : sig.length = 6772 := by simp [sig,native,hs]
  have hp : p.length = 20 := by simp [p,pk,native]
  have hrho : (sig.take 20).length = 20 := by simp [size]
  have hfield : field.length = 3740 := by simp [field,body,size]
  have hl0 : (s0.take 904).length = 904 := by simp [s0,body,size]
  have hl1 : (s1.take 904).length = 904 := by simp [s1,s0,body,size]
  have hl2 : s2.length = 1204 := by simp [s2,s1,s0,body,size]
  unfold verifier.recover_root
  simp only [signature.Reader.new,bind_ok]
  step with take_bytes 20#usize s (sig.take 20) body hrho
    (List.take_append_drop 20 sig).symm as ⟨o,r,rho,ho,hr,hr'⟩
  rw [ho]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok]
  step with digest_bytes as ⟨d,hd⟩
  step with digest_index as ⟨idx,hi⟩
  have hdigest : run (Spec.digest (sig.take 20) p (pk.drop 20) (native msg.val)) =
      (idx.val, base2b (native d.val) 10 17) := by
    rw [hr,run_hash] at hd
    have input : sig.take 20 ++ p ++ pk.drop 20 ++ Spec.FRAME ++ native msg.val =
        sig.take 20 ++ pk ++ Spec.FRAME ++ native msg.val := by
      rw [List.append_assoc _ p,List.take_append_drop]
    simp only [Spec.digest,run_bind,run_hash,run_pure,input]
    rw [← hd,fors_indices (native d.val) (by simp [native])]
    exact Prod.ext hi.symm rfl
  rw [Spec.verify,ite_eq_right (by simp [native,hs,show Spec.SIG = 6772 from rfl,Spec.N,Spec.MSG_LEN])]
  simp only [run_bind,show Spec.N = 20 from rfl,show Spec.K*(Spec.A+1)*20 = 3740 from rfl,
    show 4+Spec.V*20+5*20 = 904 from rfl]
  rw [hdigest,show (native s.val).drop (20+3740) = s0 from (List.drop_drop).symm]
  step as ⟨h0,hh0⟩
  have e0 : h0 = 5#u32 := by rw [hh0]; with_unfolding_all rfl
  rw [e0]
  step with layer_position idx idx.val 0#usize (by decide) (by simp) 5#u32 (by with_unfolding_all rfl)
    as ⟨leaf,tr,_,hl,ht⟩
  step with context_new_spec as ⟨ctx,hctx⟩
  step with set_tree as ⟨addr,ha⟩
  have hseed : native (ctx.val.take 20) = p := by
    simp [hctx,native,p,pk]
  rw [hseed,ht] at ha
  step with recover_fors addr r d leaf p _ ha field s0 hfield
    (by rw [hr']; exact (List.take_append_drop 3740 body).symm) as ⟨o',a0,r0,hf,ha0,hr0⟩
  rw [hl] at hf
  cases o' with
  | none => cases hf
  | some v =>
    simp only [Option.map_some,Option.some.injEq] at hf
    have hseed0 : native (a0.val.take 20) = p := by
      have h := congrArg (List.take 20) ha
      rw [List.append_assoc,take_field hp] at h
      have he := congrArg (List.take 20) ha0
      simp only [List.take_take,Nat.min_eq_left (by decide : 20 ≤ 29)] at he
      rw [he]
      simpa [native,List.take_take] using h
    step with recover_layer a0 r0 idx 0#u32 5#u32 v p (s0.take 904) s1 idx.val 0#usize
      hseed0 (by rw [hr0];exact (List.take_append_drop 904 s0).symm) hl0
      (by decide) rfl (by with_unfolding_all rfl) (by simp) as ⟨o0,a1,r1,i1,ho0,hrest0⟩
    rw [hf] at ho0
    rw [← ho0]
    cases o0 with
    | none =>
      simp [WP.spec_ok,run_pure,
        core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
    | some v0 =>
      obtain ⟨hp1,hr1,hi1⟩ := hrest0 (by simp)
      simp only [Option.map_some,run_bind]
      step as ⟨h1,hh1⟩
      have e1 : h1 = 5#u32 := by rw [hh1]; with_unfolding_all rfl
      rw [e1]
      step with recover_layer a1 r1 i1 1#u32 5#u32 v0 p (s1.take 904) s2 idx.val 1#usize
        hp1 (by rw [hr1];exact (List.take_append_drop 904 s1).symm) hl1
        (by decide) rfl (by with_unfolding_all rfl) (by rw [hi1,Spec.position]; simp [Spec.LAYERS])
        as ⟨o1,a2,r2,i2,ho1,hrest1⟩
      rw [← ho1]
      cases o1 with
      | none =>
        simp [WP.spec_ok,run_pure,
          core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
      | some v1 =>
        obtain ⟨hp2,hr2,hi2⟩ := hrest1 (by simp)
        simp only [Option.map_some,run_bind]
        step as ⟨h2,hh2⟩
        have e2 : h2 = 20#u32 := by rw [hh2]; with_unfolding_all rfl
        rw [e2]
        step with recover_layer a2 r2 i2 2#u32 20#u32 v1 p s2 [] idx.val 2#usize
          hp2 (by rw [hr2,List.append_nil]) hl2
          (by decide) rfl (by with_unfolding_all rfl)
          (by rw [hi2,Spec.position]; simp [Spec.LAYERS,Nat.div_div_eq_div_mul])
          as ⟨o2,_,r3,_,ho2,hrest2⟩
        rw [← ho2]
        cases o2 with
        | none =>
          simp [WP.spec_ok,run_pure,
            core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]
        | some v2 =>
          have empty : r3.val = [] := by simpa [native] using (hrest2 (by simp)).2.1
          simp only [bind_ok,Option.map_some,
            signature.Reader.is_empty,core.slice.Slice.is_empty,core.bool.Bool.then_some]
          simp [WP.spec_ok,empty]
          rw [run_pure]
          apply Bool.eq_iff_iff.mpr
          simp only [decide_eq_true_eq,beq_iff_eq,native,← List.map_drop]
          exact ⟨fun h => by rw [h],RustCrypto.ByteBridge.native_list_injective _ _⟩

/-- Public verification agrees with the reference for arbitrary signature bytes. -/
theorem verify_reference (key msg : Block 40#usize) (s : Slice U8) :
    verify key msg s = ok (run (Spec.verify (native key.val) (native msg.val) (native s.val))) := by
  rw [verify_api]
  split
  · rename_i h
    have hv := recover_verdict key msg s h
    generalize verifier.recover_root key msg s = result at hv ⊢
    cases result with
    | ret v => simp only [WP.spec_ok] at hv; rw [← hv,bind_ok]
    | div => simp at hv
    | vis e k => simp at hv
  · rename_i h
    rw [Spec.verify,ite_eq_left (Or.inr (Or.inr (by simpa [native,show Spec.SIG = 6772 from rfl] using h))),run_pure]

/-- Successful reference signatures also pass the translated public verifier.
    The key and signature hypotheses are byte correspondences, not claims
    about the translated key generator or signer. -/
theorem verify_signed (key msg : Block 40#usize) (s : Slice U8) (seed : _root_.Vector UInt8 32)
    (m : HashSig.Message) (hm : native msg.val = m.bytes.toList)
    (hk : native key.val = (run (Spec.keygen seed.toList Spec.Profile.standard.b)).1)
    (hs : run (Spec.sign (run (Spec.keygen seed.toList Spec.Profile.standard.b)).2
      m.bytes.toList) = some (native s.val)) :
    verify key msg s = ok true := by
  rw [verify_reference,verify_slices,hm,hk,sign_verify seed m _ hs]

end V160.Source

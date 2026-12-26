module
public import LeanSphincs.ForkSigner

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "Node" => Block 20#usize

private theorem complete {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) :
    ∃ x, m = ok x ∧ p x := by
  cases m with
  | ret x => exact ⟨x,rfl,(WP.spec_ok x).mp h⟩
  | div => simp at h
  | vis _ _ => simp at h

private theorem bytes_injective {n : Usize} {x y : Block n} (h : native x.val = native y.val) :
    x = y := by
  apply Aeneas.Std.Array.ext
  have b := congrArg (List.map fun i : UInt8 => (⟨i.toBitVec⟩ : U8)) h
  simpa [native,List.map_map,Function.comp_def] using b

/-- Each 32-leaf lower tree returns identical roots, path slots in the
    same order, and the same address prefix consumed by later layers. -/
theorem fork_eq_serial (a : hash.HashContext) (seed : Block 32#usize) (target : U32)
    (buf : Slice Node) (p : Bytes) (l t : Nat) (hp : p.length = 20)
    (ht : target.val < 32) (hb : buf.val.length = 5)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    ∃ root addr addr' path,
      fork_xmss a seed 5#u32 target buf = ok (root,addr,path) ∧
      tree.build_xmss a seed 5#u32 target buf = ok (root,addr',path) ∧
      addr.val.take 29 = addr'.val.take 29 := by
  obtain ⟨⟨root,addr,output⟩,left,hroot,haddr,hout⟩ := complete
    (fork_xmss_path a seed 5#u32 target buf p l t hp rfl ht (by rw [hb]; decide) ha)
  obtain ⟨⟨root',addr',output'⟩,right,hroot',haddr',hout'⟩ := complete
    (xmss_path a seed 5#u32 target buf p l t hp (by decide) ht (by rw [hb]; decide) ha)
  dsimp only at hroot haddr hout hroot' haddr' hout'
  have roots := bytes_injective (hroot.trans hroot'.symm)
  have paths : output = output' := by
    apply (Slice.eq_iff _ _).mpr
    exact List.map_injective_iff.mpr (fun _ _ h => bytes_injective h) (hout.trans hout'.symm)
  subst root' output'
  exact ⟨root,addr,addr',output,left,right,haddr.trans haddr'.symm⟩

private theorem result_injective
    {a b : core.result.Result (Block 6772#usize) signing.SignError}
    (h : signedBytes a = signedBytes b) : a = b := by
  cases a <;> cases b <;> simp only [signedBytes,Except.ok.injEq,Except.error.injEq,
    core.result.Result.Ok.injEq,core.result.Result.Err.injEq] at h ⊢
  · exact bytes_injective h
  all_goals first | exact h | contradiction

/-- On every intact cached key, the modeled parallel entry returns exactly
    the same Rust result, including the error variant and layer number. -/
theorem sign_parallel_eq_cached (key : signing.SigningKey) (msg : Block 40#usize)
    (hk : native key.public_key.val =
      (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).1)
    (ht : CacheMatches key.top (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).2) :
    signing.SigningKey.sign_parallel key msg = signing.SigningKey.sign key msg := by
  obtain ⟨x,hx,px⟩ := complete (Parallel.cached_sign key msg hk ht)
  obtain ⟨y,hy,py⟩ := complete (cached_sign key msg hk ht)
  rw [hx,hy,result_injective (px.trans py.symm)]

/-- The standard constructor supplies the cache invariants for every seed. -/
theorem sign_parallel_eq_one_shot (seed : Block 32#usize) (msg : Block 40#usize) :
    (do let key ← signing.SigningKey.from_seed seed
        signing.SigningKey.sign_parallel key msg) = signing.sign seed msg := by
  obtain ⟨key,formed,hs,hk,ht⟩ := complete (prepared_keygen seed)
  subst seed
  rw [← cached_eq_one_shot,formed,bind_ok,bind_ok]
  exact sign_parallel_eq_cached key msg hk ht

end V160.Source

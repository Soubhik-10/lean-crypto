module
public import LeanSphincs.Contracts

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run Spec.keygen
set_option maxHeartbeats 1600000

private theorem build_top (seed : Block 32#usize) (p : Block 20#usize) (sk : Spec.SecretKey)
    (hp : native p.val = sk.P)
    (keep : tree.TopTree → Prop)
    (htop : ∀ a : hash.HashContext, native (a.val.take 20) = sk.P →
      tree.TopTree.new a seed ⦃ out => keep out.1 ∧ native (out.1.nodes.val[1]!).val = sk.root ⦄) :
    signing.build_top seed p (Aeneas.Std.Array.repeat 40#usize 0#u8) ⦃ out =>
      native out.2.val = sk.P ++ sk.root ∧ keep out.1 ⦄ := by
  unfold signing.build_top
  simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨s,back,_,_,hb⟩
  step as ⟨s2,hs⟩
  step with context_new_spec as ⟨addr,ha⟩
  have prefixBytes : (back s2).val.take 20 = p.val := by
    rw [hb, hs]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  have haddr : native (addr.val.take 20) = sk.P := by
    simp [ha, prefixBytes, hp]
  step with htop addr haddr as ⟨top,_,hkeep,hroot⟩
  step as ⟨s3,restore,_,_,hr⟩
  unfold tree.TopTree.root
  step as ⟨root,hval⟩
  step as ⟨s5,hs5⟩
  have hr' : root = top.nodes.val[1]! := by
    rw [getElem!_pos _ 1 (by simp)]
    exact hval
  have finalBytes : (restore s5).val = p.val ++ root.val := by
    simp [hr, hs5, List.setSlice!, prefixBytes, List.drop_of_length_le]
  refine ⟨?_, hkeep⟩
  simp only [finalBytes, hr', ← hp, ← hroot, native, List.map_append]

/-- The signer keeps the same tree while assembling the public key. -/
theorem from_seed_cache (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (keep : tree.TopTree → Prop)
    (htop : ∀ a : hash.HashContext, native (a.val.take 20) = sk.P →
      tree.TopTree.new a seed ⦃ out => keep out.1 ∧ native (out.1.nodes.val[1]!).val = sk.root ⦄) :
    signing.SigningKey.from_seed seed ⦃ key =>
      key.seed = seed ∧ native key.public_key.val = sk.P ++ sk.root ∧ keep key.top ⦄ := by
  unfold signing.SigningKey.from_seed
  step with expand_key as ⟨p,prf,hp,_⟩
  rw [hk] at hp
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, Array.Insts.ZeroizeZeroize.zeroize, bind_ok]
  step with build_top seed p sk hp keep htop as ⟨_,_,h,hkeep⟩
  exact ⟨h,hkeep⟩

/-- Isolate the tree construction obligation. The signer itself initializes
    the seed prefix, reads cache slot one, and writes both halves of the key. -/
theorem cached_public_key (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (htop : ∀ a : hash.HashContext, native (a.val.take 20) = sk.P →
      tree.TopTree.new a seed ⦃ out => native (out.1.nodes.val[1]!).val = sk.root ⦄) :
    signing.SigningKey.from_seed seed ⦃ key =>
      key.seed = seed ∧ native key.public_key.val = sk.P ++ sk.root ⦄ := by
  apply WP.spec_mono (from_seed_cache seed sk hk (fun _ => True) (by
    intro a ha
    apply WP.spec_mono (htop a ha)
    exact fun _ h => ⟨trivial,h⟩))
  exact fun _ h => ⟨h.1,h.2.1⟩

end V160.Source

module
public import LeanSphincs.PublicLeaf
import all LeanSphincs.PublicLeaf
import all LeanSphincs.Contracts

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.wotsCounter Spec.secrets Spec.chain
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem sign_loop (a : hash.HashContext) (buf : Slice U8) (d : Block 40#usize)
    (p s : Bytes) (l t k : Nat) (hb : buf.val.length = 804)
    (hlen : (p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s).length = 74)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++
      Spec.be 1 Spec.CHAIN ++ Spec.be 4 k) :
    wots.sign_loop a buf d ⟨p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s, 0⟩ 0#usize ⦃ out =>
      out.1.val.take 34 = a.val.take 34 ∧ native out.2.val = native (buf.val.take 4) ++
        chainsAt p s l t k (fun j => (d.val.map UScalar.val).getD j 0) 40 ⦄ := by
  let stop := fun j => (d.val.map UScalar.val).getD j 0
  unfold wots.sign_loop
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × Slice U8 × hash.SecretReader × Usize => 40-st.2.2.2.val)
    (fun (addr,b,r,i) => i.val ≤ 40 ∧ addr.val.take 34 = a.val.take 34 ∧
      r = ⟨p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s, 20*i.val⟩ ∧ b.val.length = 804 ∧
      native (b.val.take (4+20*i.val)) = native (buf.val.take 4) ++ chainsAt p s l t k stop i.val)
  · rintro ⟨addr,b,r,i⟩ ⟨hi,had,hr,hb',hpre⟩
    dsimp only at hi had hr hb' hpre ⊢
    subst r
    unfold wots.sign_loop.body
    simp only [params.WOTS_CHAINS, params.NODE_BYTES]
    by_cases go : i.val < 40
    · simp only [ite_eq_left (show i < 40#usize by scalar_tac)]
      step with take_secret p s _ 40 i.val hlen go as ⟨v,r',hv,hr'⟩
      simp only [alloy_primitives.bits.fixed.FixedBytes.new, lift, bind_ok]
      step as ⟨digit,hd⟩
      have dj : stop i.val = digit.val := by
        unfold stop
        rw [read_at _ _ _ (by simp; scalar_tac)]
        simp [hd]
      have hc : (UScalar.cast .U32 i).val = i.val := by scalar_tac
      step with walk_chain addr (UScalar.cast .U32 i) 0#u8 digit v p l t k
        (by rw [had,ha]) as ⟨n,addr',hn,had'⟩
      simp only [alloy_primitives.bits.fixed.FixedBytes.as_slice]
      step as ⟨_,_⟩
      step as ⟨start,hstart⟩
      step as ⟨j,hj⟩
      step as ⟨_,_⟩
      step as ⟨last,hlast⟩
      step as ⟨part,back,_,hpart,hback⟩
      step as ⟨written,hw⟩
      · rw [hpart]; simp; omega
      refine ⟨by omega,had'.trans had,by rw [hj,hr'],?_,?_,by omega⟩
      · simp [hback,hw,List.setSlice!,Aeneas.Std.Array.to_slice,hb']
        omega
      · have piece : ((back written).val.take (4+20*j.val)) =
            b.val.take (4+20*i.val) ++ n.val := by
          have hs : start.val = 4 + 20*i.val := by omega
          have he : 4+20*j.val = (b.val.take start.val ++ n.val).length := by
            simp [hb']; omega
          rw [he,hback,hw]
          simp only [Slice.setSlice!, List.setSlice!, Aeneas.Std.Array.to_slice, Slice.from_val]
          rw [Nat.min_eq_left (show n.val.length ≤ b.val.length-start.val by simp; omega),
            List.take_length,List.take_left,hs]
        rw [piece, show ∀ xs ys, native (xs ++ ys) = native xs ++ native ys from
            fun _ _ => List.map_append, hpre,hn,hc,hv,hj,chains_next _ _ _ _ _ _ _ go,dj,
            List.append_assoc]
        with_unfolding_all rfl
    · simp only [ite_eq_right (show ¬i < 40#usize by scalar_tac), WP.spec_ok]
      rw [show i.val = 40 by omega, List.take_of_length_le (by omega)] at hpre
      exact ⟨had,hpre⟩
  · exact ⟨by decide,rfl,rfl,hb,by simp [chainsAt]⟩

/-- A successful reference search writes the four-byte counter and the
    forty chain values. The address prefix needed to build the XMSS path survives. -/
theorem sign_wots (a : hash.HashContext) (seed : Block 32#usize) (leaf : U32)
    (m : Block 20#usize) (buf : Slice U8) (limit : U64) (hl : limit.val = 2^32)
    (p : Bytes) (l t : Nat) (hp : p.length = 20) (hb : buf.val.length = 804)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t)
    (sig : Bytes) (hs : run (Spec.wotsSign p (native seed.val) l t leaf.val (native m.val)) = some sig) :
    wots.sign a seed leaf m buf limit ⦃ out =>
      out.1 = some () ∧ out.2.1.val.take 29 = a.val.take 29 ∧ native out.2.2.val = sig ⦄ := by
  unfold wots.sign
  step with domain_address a wots.WOTS_ENCODING leaf p l t ha as ⟨enc,henc,_,he⟩
  rw [show wots.WOTS_ENCODING.val = Spec.ENCODING by with_unfolding_all rfl] at he
  step with find_encoding enc m limit (by omega) p l t leaf.val he as ⟨o,addr,ho,had⟩
  have pre := congrArg (List.take 29) had
  simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 42),henc] at pre
  rw [Spec.wotsSign,run_bind,← show limit.val = Spec.ATTEMPTS from hl,← ho] at hs
  cases o with
  | none => simp [run_pure] at hs
  | some pair =>
    rcases pair with ⟨c,d⟩
    simp only [Option.map_some,run_bind,run_mapM,run_pure,Option.some.injEq] at hs
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,lift]
    step as ⟨part,back,_,hlen,hback⟩
    step as ⟨copy,hcopy⟩
    step with chain_secrets addr seed leaf p l t (by rw [pre,ha]) as ⟨r,ch,hr,hch,hchain⟩
    rw [hr]
    have written : (back copy).val = (core.num.U32.to_be_bytes c).val ++ buf.val.drop 4 := by
      simp [hback,hcopy,List.setSlice!,hb,Aeneas.Std.Array.to_slice]
    step with sign_loop ch (back copy) d p (native seed.val) l t leaf.val
      (by simp [written,hb]) (by simp [hp,Spec.adrs,Spec.be,native]) hchain as ⟨next,b,hnext,hsig⟩
    have prefix29 := congrArg (List.take 29) hnext
    simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 34),hch,pre] at prefix29
    refine ⟨prefix29,?_⟩
    have len : (run (Spec.wotsSecrets p (native seed.val) l t leaf.val)).length = 40 :=
      (secrets_shape _ _ Spec.V (Spec.adrs l t Spec.WOTS_PRF leaf.val)).1
    have head : (back copy).val.take 4 = (core.num.U32.to_be_bytes c).val := by
      simp [written]
    rw [hsig,head,be32,← hs]
    unfold chainsAt
    rw [List.take_of_length_le (by simp [len])]

end V160.Source

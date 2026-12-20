module
public import LeanSphincs.Layer
public import LeanSphincs.RecoverChains
import all LeanSphincs.Hash

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.chain Spec.digits Spec.wotsPkFromSig
set_option maxHeartbeats 1800000
set_option maxRecDepth 4096
local notation "Node" => Block 20#usize

/-- Reading a complete WOTS field returns exactly the reference result,
    including rejection when the digit sum is wrong. -/
theorem recover_wots (a : hash.HashContext) (s : Slice U8) (leaf : U32) (m : Node)
    (p : Bytes) (l t : Nat)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t)
    (c : Bytes) (xs : List Bytes) (rest : Bytes) (hc : c.length = 4)
    (hx : Fixed 20 xs) (hlen : xs.length = 40)
    (hs : native s.val = c ++ (xs.flatten ++ rest)) :
    wots.recover_wots a s leaf m ⦃ out =>
      out.1.map (fun v => native v.val) =
        run (Spec.wotsPkFromSig p l t leaf.val (native m.val) (c ++ xs.flatten)) ∧
      (out.1 ≠ none → out.2.1.val.take 29 = a.val.take 29 ∧ native out.2.2.val = rest) ⦄ := by
  unfold wots.recover_wots
  step with domain_address a _ leaf p l t ha as ⟨addr,hpre,_,had⟩
  rw [show wots.WOTS_ENCODING.val = Spec.ENCODING by with_unfolding_all rfl] at had
  step with take_bytes 4#usize s c _ hc hs as ⟨o,r,ctr,ho,hctr,hr⟩
  rw [ho]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
  step with encode as ⟨fb,addr',hf,ha'⟩
  step with codeword_at addr m ctr fb p l t leaf.val had hf as ⟨o',test⟩
  rw [hctr] at test
  rw [Spec.wotsPkFromSig,run_bind,take_field hc]
  split at test
  · rename_i hit
    rw [ite_eq_right (by simp [hit]),drop_field hc,show Spec.N = 20 from rfl,
      hx.decode (by decide),run_bind,run_mapM,run_map]
    cases o' with
    | none => cases test
    | some d =>
      simp only [Option.map_some,Option.some.injEq] at test
      have hpre' := congrArg (List.take 29) ha'
      simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 42), hpre] at hpre'
      step with domain_address addr' _ leaf p l t (by rw [hpre',ha]) as ⟨pk,hpk,_,hfull⟩
      rw [show wots.WOTS_PUBLIC_KEY.val = Spec.WOTS_PK by with_unfolding_all rfl] at hfull
      step with accumulator as ⟨acc,hacc⟩
      step with domain_address pk _ leaf p l t (by rw [hpk,hpre',ha]) as ⟨ch,hch,h34,_⟩
      rw [show wots.WOTS_CHAIN.val = Spec.CHAIN by with_unfolding_all rfl] at h34
      step with recover_chains ch r d acc p l t leaf.val h34 xs rest hx hlen hr as
        ⟨done,addr'',r',acc',hdone,haddr,hr',hacc'⟩
      rw [hdone]
      simp only [bind_ok, alloy_primitives.utils.Keccak256.finalize]
      step with truncate_spec as ⟨n,hn⟩
      have hpre'' := congrArg (List.take 29) haddr
      simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 34), hch,hpk,hpre'] at hpre''
      refine ⟨?_, fun _ => ⟨hpre'',hr'⟩⟩
      rw [Option.map_some,hn,show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
        fun ys => by simp [native], keccak_input,hacc',test,hacc,hfull,run_th]
      rfl
  · rename_i miss
    rw [ite_eq_left miss,run_pure,Option.map_eq_none_iff.mp test]
    simp [WP.spec_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

end V160.Source

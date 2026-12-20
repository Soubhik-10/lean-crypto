module
public import LeanSphincs.Walk
public import LeanSphincs.Climb

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.chain
set_option maxHeartbeats 1800000
local notation "State" => alloy_primitives.utils.Keccak256

def chainEnds (p : Bytes) (l t k : Nat) (digits : List Nat) (start : Nat) (xs : List Bytes) :=
  ((xs.zipIdx start).map fun (v,j) =>
    run (Spec.chain p l t k j v (digits.getD j 0) (Spec.W-1))).flatten

theorem recover_chains (a : hash.HashContext) (s : Slice U8) (d : Block 40#usize) (ends : State)
    (p : Bytes) (l t k : Nat)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++
      Spec.be 1 Spec.CHAIN ++ Spec.be 4 k)
    (xs : List Bytes) (rest : Bytes) (hx : Fixed 20 xs) (hlen : xs.length = 40)
    (hs : native s.val = xs.flatten ++ rest) :
    wots.recover_chains a s d ends ⦃ out =>
      out.1 = some () ∧ out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.1.val = rest ∧
      native out.2.2.2 = native ends ++ chainEnds p l t k (d.val.map UScalar.val) 0 xs ⦄ := by
  let tail := chainEnds p l t k (d.val.map UScalar.val)
  let final := native ends ++ tail 0 xs
  have total : wots.recover_chains_loop a s d ends 0#usize ⦃ out =>
      out.1 = some () ∧ out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.1.val = rest ∧
      native out.2.2.2 = final ⦄ := by
    unfold wots.recover_chains_loop
    apply loop.spec_decr_nat
      (fun st : hash.HashContext × Slice U8 × State × Usize => 40 - st.2.2.2.val)
      (fun (addr,r,acc,j) => ∃ ys : List Bytes, Fixed 20 ys ∧ j.val + ys.length = 40 ∧
        addr.val.take 34 = a.val.take 34 ∧ native r.val = ys.flatten ++ rest ∧
        native acc ++ tail j.val ys = final)
    · rintro ⟨addr,r,acc,j⟩ ⟨ys,hy,hl,haddr,hr,hfin⟩
      dsimp only at hl haddr hr hfin ⊢
      unfold wots.recover_chains_loop.body
      simp only [params.WOTS_CHAINS]
      cases ys with
      | nil =>
        have stop : ¬j < 40#usize := by simp only [List.length_nil] at hl; scalar_tac
        simp only [ite_eq_right stop, WP.spec_ok]
        simp only [List.flatten_nil, List.nil_append] at hr
        simp only [tail, chainEnds, List.zipIdx_nil, List.map_nil, List.flatten_nil,
          List.append_nil] at hfin
        exact ⟨trivial,haddr,hr,hfin⟩
      | cons x ys =>
        simp only [List.length_cons] at hl
        have go : j < 40#usize := by scalar_tac
        simp only [ite_eq_left go]
        simp only [List.flatten_cons, List.append_assoc] at hr
        step with take_bytes 20#usize r x _ (hy x (by simp)) hr as ⟨o,r',v,ho,hv,hr'⟩
        rw [ho]
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift,
          alloy_primitives.bits.fixed.FixedBytes.new]
        step as ⟨digit,hd⟩
        have dj : (d.val.map UScalar.val).getD j.val 0 = digit.val := by
          rw [read_at _ _ _ (by simp; scalar_tac)]
          simp [hd]
        have hc : (UScalar.cast .U32 j).val = j.val := by scalar_tac
        step with walk_chain addr (UScalar.cast .U32 j) digit params.CHAIN_END v p l t k (by rw [haddr,ha]) as ⟨n,addr',hn,had⟩
        simp only [alloy_primitives.utils.Keccak256.update,
          alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
        step as ⟨j',hj'⟩
        refine ⟨⟨ys, fun b h => hy b (by simp [h]), by omega, had.trans haddr,hr',?_⟩,by omega⟩
        have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
        rw [app, show n.to_slice.val = n.val by simp [Aeneas.Std.Array.to_slice], hn,hc,hv,hj']
        simpa only [tail,chainEnds,List.zipIdx_cons,List.map_cons,List.flatten_cons,
          dj,List.append_assoc,show params.CHAIN_END.val = Spec.W-1 by with_unfolding_all rfl] using hfin
    · exact ⟨xs,hx, by simpa using hlen,rfl,hs,rfl⟩
  unfold wots.recover_chains
  step with total as ⟨o,addr,r,acc,ho,haddr,hr,hacc⟩
  exact ⟨ho,haddr,hr,hacc⟩

end V160.Source

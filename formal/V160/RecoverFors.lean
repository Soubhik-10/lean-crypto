module
public import LeanSphincs.ForsClimb
public import LeanSphincs.Index
import all LeanSphincs.Hash

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.climb Spec.forsPkFromSig
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
local notation "State" => alloy_primitives.utils.Keccak256

private def roots (p : Bytes) (t k : Nat) (indices : List Nat) (start : Nat) (xs : List Bytes) :=
  ((((indices.drop start).zip xs).zipIdx start).map fun ((i, b), j) =>
    let node := Spec.forsNode p t k j
    run (Spec.climb node (run (node 0 i (b.take 20))) i (Spec.chunks (b.drop 20) 20))).flatten

private theorem recover_trees (a : hash.HashContext) (s : Slice U8)
    (d : Block 32#usize) (acc : State) (p : Bytes) (t k : Nat)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 0 ++ Spec.be 8 t ++
      Spec.be 1 Spec.FORS_TREE ++ Spec.be 4 k)
    (xs : List Bytes) (rest : Bytes) (hx : Fixed 220 xs) (hlen : xs.length = 17)
    (hs : native s.val = xs.flatten ++ rest) :
    fors.recover_trees a s d acc ⦃ out =>
      out.1 = some () ∧ out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.1.val = rest ∧
      native out.2.2.2 = native acc ++ roots p t k (base2b (native d.val) 10 17) 0 xs ⦄ := by
  let idx := base2b (native d.val) 10 17
  let final := native acc ++ roots p t k idx 0 xs
  have total : fors.recover_trees_loop a s d acc 0#usize ⦃ out =>
      out.1 = some () ∧ out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.1.val = rest ∧
      native out.2.2.2 = final ⦄ := by
    unfold fors.recover_trees_loop
    apply loop.spec_decr_nat
      (fun st : hash.HashContext × Slice U8 × State × Usize => 17 - st.2.2.2.val)
      (fun (addr,r,buf,j) => ∃ ys : List Bytes, Fixed 220 ys ∧ j.val + ys.length = 17 ∧
        addr.val.take 34 = a.val.take 34 ∧ native r.val = ys.flatten ++ rest ∧
        native buf ++ roots p t k idx j.val ys = final)
    · rintro ⟨addr,r,buf,j⟩ ⟨ys,hy,hl,haddr,hr,hfin⟩
      dsimp only at hl haddr hr hfin ⊢
      unfold fors.recover_trees_loop.body
      simp only [params.FORS_TREES]
      cases ys with
      | nil =>
        have stop : ¬j < 17#usize := by simp only [List.length_nil] at hl; scalar_tac
        simp only [ite_eq_right stop, WP.spec_ok]
        simp only [List.flatten_nil,List.nil_append] at hr
        simp [roots] at hfin
        exact ⟨trivial,haddr,hr,hfin⟩
      | cons x ys =>
        simp only [List.length_cons] at hl
        have go : j < 17#usize := by scalar_tac
        have hi : j.val < idx.length := by simp [idx,base2b]; omega
        have hx' := hy x (by simp)
        obtain ⟨path,hpath,hlen',hflat⟩ := split_blocks 20 10 (x.drop 20)
          (by rw [List.length_drop,hx'])
        simp only [ite_eq_left go]
        step with fors_position d j (by omega) as ⟨pos,hpos⟩
        change pos.val = j.val*1024 + idx[j.val]! at hpos
        rw [getElem!_pos idx j.val hi] at hpos
        step with set_position as ⟨ctx,hctx,hfull⟩
        have bytes : native r.val = x.take 20 ++ (path.flatten ++ (ys.flatten ++ rest)) := by
          rw [hflat,← List.append_assoc,List.take_append_drop]
          simpa only [List.flatten_cons,List.append_assoc] using hr
        step with take_bytes 20#usize r (x.take 20) _ (by simp [hx']) bytes as ⟨o,r',v,ho,hv,hr'⟩
        rw [ho]
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok]
        have adr : native (ctx.val.take 42) = p ++ Spec.adrs 0 t Spec.FORS_TREE k 0 pos.val := by
          rw [hfull,haddr,ha]
          simp only [Spec.adrs,List.append_assoc]
        step with hash_node ctx v p _ adr as ⟨node,ctx',hn,had⟩
        have h34 := congrArg (List.take 34) had
        simp only [List.take_take,Nat.min_eq_left (by decide : 34 ≤ 42),hctx,haddr] at h34
        step with climb_fors ctx' r' pos node p t k j.val idx[j.val] hpos
          (by rw [h34,ha]) path _ hpath hlen' hr' as ⟨o',addr',r'',hout,ha',hr''⟩
        cases o' with
        | none => cases hout
        | some root =>
          simp only [Option.map_some,Option.some.injEq] at hout
          simp only [alloy_primitives.utils.Keccak256.update,
            alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
          step as ⟨j',hj'⟩
          refine ⟨⟨ys,fun b h => hy b (by simp [h]),by omega,ha'.trans h34,hr'',?_⟩,by omega⟩
          have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
          rw [app,show root.to_slice.val = root.val by simp [Aeneas.Std.Array.to_slice],
            hout,hn,hv,hpos,hj']
          simp only [roots,List.drop_eq_getElem_cons hi,List.zip_cons_cons,List.zipIdx_cons,
            List.map_cons,List.flatten_cons,← hflat,hpath.decode (by decide)] at hfin
          rw [List.append_assoc]
          exact hfin
    · exact ⟨xs,hx,by simpa using hlen,rfl,hs,rfl⟩
  unfold fors.recover_trees
  step with total as ⟨o,addr,r,buf,ho,haddr,hr,hbuf⟩
  exact ⟨ho,haddr,hr,hbuf⟩

/-- The 17 openings occupy exactly 3,740 bytes. Each leaf and its path contribute
    one root in signature order. The following hypertree bytes are untouched. -/
theorem recover_fors (a : hash.HashContext) (s : Slice U8) (d : Block 32#usize)
    (leaf : U32) (p : Bytes) (t : Nat)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 0 ++ Spec.be 8 t)
    (sig rest : Bytes) (hl : sig.length = 3740) (hs : native s.val = sig ++ rest) :
    fors.recover_fors a s d leaf ⦃ out =>
      out.1.map (fun v => native v.val) =
        some (run (Spec.forsPkFromSig p t leaf.val (base2b (native d.val) 10 17) sig)) ∧
      out.2.1.val.take 29 = a.val.take 29 ∧ native out.2.2.val = rest ⦄ := by
  obtain ⟨xs,hx,hlen,hflat⟩ := split_blocks 220 17 sig hl
  rw [← hflat] at hs ⊢
  unfold fors.recover_fors
  step with domain_address a _ leaf p 0 t ha as ⟨pk,hpk,_,hfull⟩
  rw [show fors.FORS_PUBLIC_KEY.val = Spec.FORS_ROOTS by with_unfolding_all rfl] at hfull
  step with accumulator as ⟨acc,hacc⟩
  step with domain_address pk _ leaf p 0 t (by rw [hpk,ha]) as ⟨ctx,hctx,h34,_⟩
  rw [show fors.FORS_TREE.val = Spec.FORS_TREE by with_unfolding_all rfl] at h34
  step with recover_trees ctx s d acc p t leaf.val h34 xs rest hx hlen hs as
    ⟨o,addr,r,buf,ho,haddr,hr,hbuf⟩
  rw [ho]
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch,bind_ok,
    alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec as ⟨v,hv⟩
  have keep := congrArg (List.take 29) haddr
  simp only [List.take_take,Nat.min_eq_left (by decide : 29 ≤ 34),hctx,hpk] at keep
  refine ⟨?_,keep,hr⟩
  rw [Option.map_some,hv,show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
    fun ys => by simp [native],keccak_input,hbuf,hacc,hfull]
  simp only [Spec.forsPkFromSig,show (Spec.A+1)*Spec.N = 220 from rfl,hx.decode (by decide),
    run_bind,run_mapM,run_th,roots,List.drop_zero]
  rfl

end V160.Source

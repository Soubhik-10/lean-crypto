module
public import LeanSphincs.Parent
public import V160.Roots

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th
set_option maxHeartbeats 2000000
set_option maxRecDepth 4096
local notation "Node" => Block 20#usize

theorem take_bytes (n : Usize) (s : Slice U8) (x rest : Bytes) (hx : x.length = n.val)
    (hs : native s.val = x ++ rest) :
    signature.Reader.take n s ⦃ out =>
      ∃ n, out.1 = some n ∧ native n.val = x ∧ native out.2.val = rest ⦄ := by
  have hl := congrArg List.length hs
  simp only [native, List.length_map, List.length_append, hx] at hl
  rw [read_field, dite_eq_left (show n.val ≤ s.val.length by omega)]
  have ht := congrArg (List.take n.val) hs
  have hd := congrArg (List.drop n.val) hs
  rw [take_field hx] at ht
  rw [drop_field hx] at hd
  simp only [WP.spec_ok, RustParser.readPrefix, RustParser.readSuffix,
    Slice.from_val]
  exact ⟨_,rfl,by simpa [native] using ht,by simpa [native] using hd⟩

private theorem parity (pos : U32) :
    ((pos &&& 1#u32) != 0#u32) = decide (pos.val % 2 ≠ 0) := by
  have h : pos &&& 1#u32 = 0#u32 ↔ pos.val % 2 = 0 := by
    rw [UScalar.eq_equiv, UScalar.val_and, show (1#u32).val = 1 from rfl,
      Nat.and_one_is_mod]
    rfl
  apply Bool.eq_iff_iff.mpr
  simp only [bne_iff_ne, ne_eq, decide_eq_true_eq, h]

private def remaining (p adr : Bytes) (leaf level : Nat) (node : Bytes) (xs : List Bytes) :=
  (xs.zipIdx level).foldl (fun v pair =>
    run (Spec.th p (adr ++ Spec.be 4 (pair.2+1) ++ Spec.be 4 (leaf/2^(pair.2+1)))
      (if leaf/2^pair.2 % 2 = 0 then v ++ pair.1 else pair.1 ++ v))) node

/-- Climbing a complete authentication path consumes only its sibling bytes.
    The same contract covers the short and top XMSS trees. -/
theorem climb_path_bytes (a : hash.HashContext) (s : Slice U8) (leaf height : U32) (node : Node)
    (p adr : Bytes) (ha : native (a.val.take 34) = p ++ adr)
    (xs : List Bytes) (rest : Bytes) (hx : Fixed 20 xs) (hlen : xs.length = height.val)
    (hs : native s.val = xs.flatten ++ rest) :
    tree.climb a s leaf height node ⦃ out =>
      out.1.map (fun n => native n.val) = some (run (Spec.climb
        (fun z i => Spec.th p (adr ++ Spec.be 4 z ++ Spec.be 4 i)) (native node.val) leaf.val xs)) ∧
      out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.val = rest ⦄ := by
  let final := remaining p adr leaf.val 0 (native node.val) xs
  have loop_ok : tree.climb_loop a s leaf height node 0#u32 ⦃ out =>
      out.1.map (fun n => native n.val) = some final ∧
      out.2.1.val.take 34 = a.val.take 34 ∧ native out.2.2.val = rest ⦄ := by
    unfold tree.climb_loop
    apply loop.spec_decr_nat
      (fun st : hash.HashContext × Slice U8 × U32 × Node × U32 => height.val - st.2.2.2.2.val)
      (fun (addr,r,pos,n,z) => ∃ ys : List Bytes, Fixed 20 ys ∧ z.val + ys.length = height.val ∧
        addr.val.take 34 = a.val.take 34 ∧ native r.val = ys.flatten ++ rest ∧
        pos.val = leaf.val / 2^z.val ∧ remaining p adr leaf.val z.val (native n.val) ys = final)
    · rintro ⟨addr,r,pos,n,z⟩ ⟨ys,hy,hl,haddr,hr,hpos,hfin⟩
      dsimp only at hl haddr hr hpos hfin ⊢
      unfold tree.climb_loop.body
      cases ys with
      | nil =>
        have stop : ¬z < height := by simp only [List.length_nil] at hl; scalar_tac
        simp only [ite_eq_right stop, WP.spec_ok, Option.map_some, Option.some.injEq]
        simp only [List.flatten_nil, List.nil_append] at hr
        exact ⟨hfin,haddr,hr⟩
      | cons x ys =>
        simp only [List.length_cons] at hl
        have go : z < height := by scalar_tac
        simp only [ite_eq_left go]
        step as ⟨next,hnext⟩
        step as ⟨idx,hidx⟩
        have hi : idx.val = leaf.val / 2^next.val := by
          rw [hnext, Nat.pow_succ, ← Nat.div_div_eq_div_mul, ← hpos]
          simpa [Nat.shiftRight_eq_div_pow] using hidx
        step with set_position as ⟨ctx,hctx,hfull⟩
        rw [haddr,ha,List.append_assoc p, List.append_assoc p] at hfull
        simp only [List.flatten_cons, List.append_assoc] at hr
        have hx' := hy x (by simp)
        step with take_bytes 20#usize r x _ hx' hr as ⟨o,r',sibling,ho,hb,hr'⟩
        rw [ho]
        simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok, lift]
        step with hash_parent ctx n sibling _ p _ hfull as ⟨parent,addr',hp,haddr'⟩
        have hpre := congrArg (List.take 34) haddr'
        simp only [List.take_take, Nat.min_eq_left (by decide : 34 ≤ 42)] at hpre
        refine ⟨⟨ys, fun b h => hy b (by simp [h]), by omega, hpre.trans (hctx.trans haddr),
          hr', hi, ?_⟩,by omega⟩
        rw [hp, parity, hpos, hb, hi, hnext]
        simpa only [remaining, List.zipIdx_cons, List.foldl_cons, List.append_assoc, ne_eq,
          decide_eq_true_eq, ite_not] using hfin
    · exact ⟨xs,hx,by simpa using hlen,rfl,hs,by simp,rfl⟩
  unfold tree.climb
  step with loop_ok as ⟨o,addr,r,ho,haddr,hr⟩
  rw [Spec.climb, run_foldlM]
  exact ⟨ho,haddr,hr⟩

end V160.Source

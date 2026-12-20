module
public import LeanSphincs.Parent
import all LeanSphincs.Hash

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.chain
set_option maxHeartbeats 1800000
local notation "Node" => Block 20#usize

@[local step] private theorem first_chunk (n : Usize) (bytes : Slice U8)
    (h : n.val ≤ bytes.val.length) :
    core.slice.Slice.first_chunk n bytes ⦃ out => out = some (RustParser.readPrefix n bytes h) ⦄ := by
  simp [core.slice.Slice.first_chunk, h, WP.spec_ok]

private theorem node_input (a : hash.HashContext) (node : Node) :
    hash.HashContext.node_input a node ⦃ out =>
      out.1.val = a.val.take 42 ++ node.val ∧ out.2.val.take 42 = a.val.take 42 ⦄ := by
  unfold hash.HashContext.node_input
  simp only [hash.NODE_INPUT_BYTES, hash.PREFIX_BYTES, params.NODE_BYTES]
  step*
  simp_all [core.option.Option.expect, WP.spec_ok, RustParser.readPrefix, List.setSlice!,
    List.take_append, List.take_of_length_le]

theorem hash_node (a : hash.HashContext) (node : Node) (p adr : Bytes)
    (ha : native (a.val.take 42) = p ++ adr) :
    hash.HashContext.hash_node a node ⦃ out =>
      native out.1.val = run (Spec.th p adr (native node.val)) ∧ out.2.val.take 42 = a.val.take 42 ⦄ := by
  unfold hash.HashContext.hash_node
  simp only [alloy_primitives.utils.keccak256_uncached, Shared0T.Insts.CoreConvertAsRef.as_ref,
    Aeneas.Std.Array.Insts.CoreConvertAsRefSlice.as_ref]
  step with node_input as ⟨input,addr,hin,had⟩
  step with truncate_spec as ⟨val,hv⟩
  refine ⟨?_,had⟩
  have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
  rw [hv, show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
    fun ys => by simp [native], keccak_input, run_th]
  simp only [Slice.from_val, hin, app, ha, th, valueBytes]

theorem accumulator (a : hash.HashContext) :
    hash.HashContext.accumulator a ⦃ out => out = a.val.take 42 ⦄ := by
  unfold hash.HashContext.accumulator
  simp only [alloy_primitives.utils.Keccak256.new, alloy_primitives.utils.Keccak256.update,
    Shared0T.Insts.CoreConvertAsRef.as_ref, Slice.Insts.CoreConvertAsRefSlice.as_ref,
    hash.PREFIX_BYTES, params.NODE_BYTES]
  step*
  simp_all [List.slice]

/-- The Rust chain walk updates the last two address words at every step,
    retaining the seed, layer, tree and key-pair address for the next chain. -/
theorem walk_chain (a : hash.HashContext) (chain : U32) (start stop : U8) (node : Node)
    (p : Bytes) (l t k : Nat)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++
      Spec.be 1 Spec.CHAIN ++ Spec.be 4 k) :
    wots.walk_chain a chain start stop node ⦃ out =>
      native out.1.val = run (Spec.chain p l t k chain.val (native node.val) start.val stop.val) ∧
      out.2.val.take 34 = a.val.take 34 ⦄ := by
  let walk (x : Node) (i : U8) := run (Spec.chain p l t k chain.val (native x.val) i.val stop.val)
  have total : wots.walk_chain_loop a chain stop node start ⦃ out =>
      native out.1.val = walk node start ∧ out.2.val.take 34 = a.val.take 34 ⦄ := by
    unfold wots.walk_chain_loop
    apply loop.spec_decr_nat (fun s : hash.HashContext × Node × U8 => stop.val - s.2.2.val)
      (fun (addr,v,i) => addr.val.take 34 = a.val.take 34 ∧ walk v i = walk node start)
    · rintro ⟨addr,v,i⟩ ⟨haddr,hw⟩
      dsimp only at haddr hw ⊢
      unfold wots.walk_chain_loop.body
      split <;> rename_i h
      · have hi : i.val < stop.val := h
        simp only [lift, bind_ok]
        step with set_position as ⟨ctx,hctx,hfull⟩
        rw [haddr, ha, core.convert.num.FromU32U8.from_val_eq] at hfull
        have hp : native (ctx.val.take 42) = p ++ Spec.adrs l t Spec.CHAIN k chain.val i.val := by
          simpa only [Spec.adrs, List.append_assoc] using hfull
        step with hash_node ctx v p _ hp as ⟨next,addr',hn,had⟩
        step as ⟨ix,hix⟩
        have hpre := congrArg (List.take 34) had
        simp only [List.take_take, Nat.min_eq_left (by decide : 34 ≤ 42)] at hpre
        refine ⟨hpre.trans (hctx.trans haddr), ?_, by omega⟩
        rw [← hw]
        simp only [walk, Spec.chain, run_foldlM, hn, hix]
        rw [show stop.val - i.val = (stop.val - (i.val+1)) + 1 by omega, List.range'_succ, List.foldl_cons]
      · have hz : stop.val-i.val = 0 := by have : ¬i.val < stop.val := h; omega
        simp only [WP.spec_ok]
        refine ⟨?_,haddr⟩
        rw [← hw]
        simp only [walk, Spec.chain, run_foldlM, hz]
        rfl
    · exact ⟨rfl,rfl⟩
  unfold wots.walk_chain
  step with total
  exact ⟨out_post,out_post1⟩

end V160.Source

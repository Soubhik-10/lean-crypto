module
public import RustCrypto.Wots.Avx2.Prefix
public import RustCrypto.Wots.Avx2.ReadFull
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsRecover RustCrypto.TweakableBridge RustCrypto.AddressBridge
set_option maxHeartbeats 600000
set_option maxRecDepth 8192

/-- A window consumes all available complete nodes. Its endpoints are appended only when the window is complete. -/
@[step] theorem chains_body_spec (address : Address) (reader : Slice U8) (ends : List U8)
    (addresses : Aeneas.Std.Array Address 4#usize) (digits : Digits) (word : Sphincs.Encoding)
    (offset : Usize) (original : List U8) (initial : List UInt8)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hi : offset.val < 72) (hlen : 18*offset.val ≤ original.length)
    (hr : reader.val = original.drop (18*offset.val))
    (he : ends.map (fun b => UInt8.ofBitVec b.bv) = initial ++ endsBefore (endVector original word seed layer tree leaf) offset.val)
    (hdigits : digitRelation digits word) (ha : chainFrame address seed layer tree leaf)
    (has : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_chains_loop0.body digits address reader ends addresses offset ⦃ out =>
      match out with
      | .done (o,a,r,_) => o = none ∧ a = address ∧ original.length < 1296 ∧
          r.val = original.drop (18*min 72 (original.length/18))
      | .cont (a,r,e,aa,n) => offset.val < n.val ∧ n.val ≤ 72 ∧ 18*n.val ≤ original.length ∧
          chainFrame a seed layer tree leaf ∧ (∀ j < 4, chainFrame (aa[j]!) seed layer tree leaf) ∧
          r.val = original.drop (18*n.val) ∧ e.map (fun b => UInt8.ofBitVec b.bv) =
            initial ++ endsBefore (endVector original word seed layer tree leaf) n.val ⦄ := by
  have hremain := congrArg List.length hr
  simp only [List.length_drop] at hremain
  unfold lean_sphincs.wots.recover_chains_loop0.body
  simp only [lean_sphincs.params.WOTS_CHAINS, lean_sphincs.wots.CHAINS_PER_WINDOW]
  have hrun : offset < 72#usize := by scalar_tac
  simp only [ite_eq_left hrun]
  step as ⟨left,hleft⟩
  simp only [lift, bind_ok]
  generalize hdef : core.cmp.impls.OrdUsize.min left 16#usize = width
  have hleft' : left.val = 72-offset.val := by scalar_tac
  have hwidth : width.val = min (72-offset.val) 16 := by
    rw [← hdef]
    simp only [core.cmp.impls.OrdUsize.min]
    split <;> scalar_tac
  have hw : width.val ≤ 16 := by omega
  have hb : offset.val+width.val ≤ 72 := by omega
  step with read_window_total_spec reader width hw as ⟨o,r,hr',ho⟩
  cases o with
  | none =>
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok, true_and]
    refine ⟨by omega, ?_⟩
    rw [hr', hr, List.drop_drop, List.length_drop]
    congr 1
    omega
  | some nodes =>
    obtain ⟨hcap,hvalues⟩ := ho
    simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_ok]
    step with recover_window_statement_spec address addresses nodes digits word offset width seed layer tree leaf
      hi hw hb hdigits ha has as ⟨roots,a,aa,ha',has',hroots⟩
    have hv (j : Nat) (hj : j < width.val) : nativeNode (roots[j]!) =
        endVector original word seed layer tree leaf ⟨offset.val+j, by change offset.val+j < 72; omega⟩ := by
      rw [hroots j hj]
      unfold endVector
      congr 1
      change HashSig.ofLittleEndianBytes 18 (native (nodes[j]!)).toList = _
      simp only [native_list, hvalues j (by omega), ite_eq_left hj, hr, Sphincs.digestsOfPayload,
        List.map_take, List.map_drop, List.drop_drop, Nat.mul_add]
    step with append_window_spec r ends width roots offset.val initial (endVector original word seed layer tree leaf)
      hw hb he hv as ⟨r',e,hr'',he'⟩
    step as ⟨n,hn⟩
    have hn' : n.val = offset.val+width.val := by scalar_tac
    refine ⟨by omega, by omega, by omega, ha', has', ?_, by simpa only [hn'] using he'⟩
    rw [hr'', hr', hr, List.drop_drop, List.length_drop]
    congr 1
    omega
end RustCrypto.WotsAvx2

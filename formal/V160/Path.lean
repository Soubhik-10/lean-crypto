module
public import LeanSphincs.Contracts

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160

/-- The signer writes exactly the selected nodes, in order. The two short
    layers pass five slots of a twenty-node buffer. FORS uses ten slots. -/
theorem write_path {n : Usize} (nodes : Aeneas.Std.Array (Block 20#usize) n)
    (out : Slice U8) (height : Nat) (hn : height ≤ n.val)
    (ho : out.val.length = height * 20) :
    signature.write_nodes out nodes ⦃ bytes =>
      bytes.val = (nodes.val.take height).flatMap fun x => x.val ⦄ := by
  let written (i : Nat) := (nodes.val.take i).flatMap fun x => x.val
  unfold signature.write_nodes signature.write_nodes_loop
  apply loop.spec_decr_nat (fun s : Slice U8 × Usize => height - s.2.val)
    (fun s => s.2.val ≤ height ∧ (written s.2.val).length = s.2.val * 20 ∧
      s.1.val = written s.2.val ++ out.val.drop (s.2.val * 20))
  · rintro ⟨buf,i⟩ ⟨hi,hp,hbuf⟩
    dsimp only at hi hp hbuf ⊢
    have hlen : buf.val.length = height * 20 := by
      rw [hbuf, List.length_append, hp, List.length_drop, ho]
      omega
    unfold signature.write_nodes_loop.body
    simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice]
    by_cases h : i.val < height
    · have hrun : i < n := by scalar_tac
      have hidx : i.val < nodes.val.length := by simp; omega
      have hs : written (i.val+1) = written i.val ++ nodes.val[i.val].val := by
        unfold written
        rw [List.take_succ_eq_append_getElem hidx]
        simp only [List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
      simp only [ite_eq_left hrun]
      step*
      have room : min 20 (height * 20 - i.val * 20) = 20 := by omega
      rw [i4_post, hs]
      simp_all [List.setSlice!, List.drop_append, List.drop_drop, List.drop_of_length_le,
        Nat.add_mul, List.append_assoc]
      omega
    · have hdone : i.val = height := by omega
      have full : buf.val = written height := by
        rw [hbuf, hdone, ← ho, List.drop_length, List.append_nil]
      split
      · step as ⟨q,hq⟩
        have stop : ¬ i < q := by scalar_tac
        simp only [stop, ite_false, WP.spec_ok]
        exact full
      · simpa only [WP.spec_ok] using full
  · simp [written]

end V160.Source

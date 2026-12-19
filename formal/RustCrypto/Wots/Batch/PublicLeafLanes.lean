module
public import RustCrypto.Wots.Prf
public import RustCrypto.Hash.Batch.Nodes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsBatchLeaf
open RustCrypto.WotsChain RustCrypto.WotsEthlib
open Implementation.Shake256 (Reader)
open RustCrypto.BatchNodes (width)
abbrev Values := Aeneas.Std.Array Node width
abbrev Addresses := Aeneas.Std.Array Address width

private theorem read_body (r : Reader) (values : Values) (lane : Usize) (hl : lane.val < width.val) :
    lean_sphincs.wots.public_leaf_loop0_loop0.body r values lane ⦃ out =>
      match out with
      | .done _ => False
      | .cont (next,vals,k) => next = {r with offset := r.offset+18} ∧
          vals = values.set lane (WotsSource.streamNode r) ∧ k.val = lane.val+1 ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop0.body
  have hrun : lane < width := by scalar_tac
  simp only [lean_sphincs.hash.batch.WIDTH,ite_eq_left hrun,alloy_primitives.bits.fixed.FixedBytes.new]
  step*
  have hnode : a = WotsSource.streamNode r := by
    apply Aeneas.Std.Array.ext
    simpa only [WotsSource.streamNode,Aeneas.Std.Array.from_val] using a_post
  exact ⟨by simpa [Implementation.Shake256.read_cursor] using secrets1_post,by simpa only [hnode] using a1_post,lane1_post⟩

@[step] theorem read_secrets (r : Reader) (initial : Values) :
    lean_sphincs.wots.public_leaf_loop0_loop0 r initial 0#usize ⦃ out =>
      out.1 = {r with offset := r.offset+18*width.val} ∧
      ∀ j < width.val, out.2[j]! = WotsSource.streamNode {r with offset := r.offset+18*j} ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop0
  apply loop.spec_decr_nat (fun s : Reader × Values × Usize => width.val - s.2.2.val)
    (fun s => s.2.2.val ≤ width.val ∧ s.1 = {r with offset := r.offset+18*s.2.2.val} ∧
      ∀ j < s.2.2.val, s.2.1[j]! = WotsSource.streamNode {r with offset := r.offset+18*j})
  · rintro ⟨cur,vals,lane⟩ ⟨hb,hr,hv⟩
    dsimp only at hb hr hv
    by_cases hl : lane.val < width.val
    · apply WP.spec_mono (read_body cur vals lane hl)
      rintro (⟨next,vs,k⟩ | _) h
      swap
      · exact False.elim h
      · obtain ⟨hn,hs,hk⟩ := h
        dsimp only
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · rw [hn,hr,hk]
          congr 1
        · intro j hj
          rw [hs,BatchNodes.array_set_read _ _ _ _ (by omega)]
          by_cases he : j = lane.val
          · subst j
            simp [hr]
          · rw [ite_eq_right he]
            exact hv j (by omega)
    · have hstop : ¬lane < width := by scalar_tac
      have he : lane.val = width.val := by omega
      simpa only [lean_sphincs.wots.public_leaf_loop0_loop0.body,lean_sphincs.hash.batch.WIDTH,ite_eq_right hstop,WP.spec_ok,←he] using And.intro hr hv
  · exact ⟨Nat.zero_le _,by simp,by simp⟩

private theorem position_body (chain : Usize) (step : U8) (addrs : Addresses) (lane : Usize)
    (hl : lane.val < width.val) (hc : chain.val < 36) :
    lean_sphincs.wots.public_leaf_loop0_loop1_loop0.body chain step addrs lane ⦃ out =>
      match out with
      | .done _ => False
      | .cont (next,k) => k.val = lane.val+1 ∧ next = addrs.set lane
          (positioned (addrs[lane.val]!) (stepWord (chain.val+lane.val)) (stepWord step.val)) ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop1_loop0.body
  have hb : lane < width := by scalar_tac
  have hsmall : width.val ≤ 36 := by decide
  simp only [lean_sphincs.hash.batch.WIDTH,ite_eq_left hb]
  step as ⟨a,back,ha,hback⟩
  step as ⟨sum,hs⟩
  step as ⟨word,hw⟩
  step with widen_step_spec step as ⟨sw,hsw⟩
  step with RustCrypto.set_position_spec a word sw as ⟨updated,hu⟩
  step as ⟨k,hk⟩
  have ha' : a = addrs[lane.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos addrs.val lane.val (by scalar_tac)]
    exact ha
  have hw' : word = stepWord (chain.val+lane.val) := by
    apply UScalar.eq_of_val_eq
    change word.val = (chain.val+lane.val)%4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  have hs' : sw = stepWord step.val := by
    apply UScalar.eq_of_val_eq
    change sw.val = step.val%4294967296
    rw [Nat.mod_eq_of_lt (by scalar_tac)]
    exact hsw
  refine ⟨hk,?_⟩
  rw [hback]
  congr 1
  apply Aeneas.Std.Array.ext
  simpa only [positioned,Aeneas.Std.Array.from_val,ha',hw',hs'] using hu

@[step] theorem position_lanes (original : Addresses) (chain : Usize) (step : U8) (hc : chain.val < 36) :
    lean_sphincs.wots.public_leaf_loop0_loop1_loop0 original chain step 0#usize ⦃ out =>
      ∀ j < width.val, out[j]! = positioned (original[j]!) (stepWord (chain.val+j)) (stepWord step.val) ⦄ := by
  unfold lean_sphincs.wots.public_leaf_loop0_loop1_loop0
  let pos := fun j => positioned (original[j]!) (stepWord (chain.val+j)) (stepWord step.val)
  apply loop.spec_decr_nat (fun s : Addresses × Usize => width.val - s.2.val)
    (fun s => s.2.val ≤ width.val ∧ ∀ j < width.val, s.1[j]! = if j < s.2.val then pos j else original[j]!)
  · rintro ⟨addrs,lane⟩ ⟨hb,ha⟩
    dsimp only at hb ha
    by_cases hl : lane.val < width.val
    · apply WP.spec_mono (position_body chain step addrs lane hl hc)
      rintro (⟨next,k⟩ | _) h
      swap
      · exact False.elim h
      · obtain ⟨hk,hn⟩ := h
        dsimp only
        refine ⟨⟨by omega,?_⟩,by omega⟩
        intro j hj
        rw [hn,BatchNodes.array_set_read _ _ _ _ hj,hk]
        by_cases he : j = lane.val
        · subst j
          simp [ha lane.val hl,pos]
        · have ht : j < lane.val+1 ↔ j < lane.val := by omega
          simpa only [ite_eq_right he,ht] using ha j hj
    · have hstop : ¬lane < width := by scalar_tac
      have he : lane.val = width.val := by omega
      simp only [lean_sphincs.wots.public_leaf_loop0_loop1_loop0.body,lean_sphincs.hash.batch.WIDTH,ite_eq_right hstop,WP.spec_ok]
      intro j hj
      simpa only [he,ite_eq_left hj] using ha j hj
  · exact ⟨Nat.zero_le _,by simp⟩

end RustCrypto.WotsBatchLeaf

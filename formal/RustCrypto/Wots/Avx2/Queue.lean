module
public import RustCrypto.Wots.Avx2.ScatterNative
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

/-- Membership in the live prefix of the source batching queue. -/
def queued (chains : Aeneas.Std.Array Usize width) (count j : Nat) : Prop :=
  ∃ lane < count, lane < width.val ∧ j = (chains[lane]!).val

noncomputable instance (chains : Aeneas.Std.Array Usize width) (count j : Nat) : Decidable (queued chains count j) :=
  Classical.propDecidable _

theorem queued_zero (chains : Aeneas.Std.Array Usize width) (j : Nat) : ¬queued chains 0 j := by
  rintro ⟨lane,h,_⟩
  omega

theorem queued_full (chains : Aeneas.Std.Array Usize width) (j : Nat) :
    selected chains 0 width.val j = true ↔ queued chains width.val j := by
  simp only [selected,List.any_eq_true,List.mem_range',Nat.zero_add,Nat.one_mul,beq_iff_eq,queued]
  constructor
  · rintro ⟨lane,⟨i,hi,he⟩,hj⟩
    exact ⟨lane,by omega,by omega,hj⟩
  · rintro ⟨i,hi,_,hj⟩
    exact ⟨i,⟨i,hi,rfl⟩,hj⟩

theorem queued_append (chains : Aeneas.Std.Array Usize width) (count chain : Usize)
    (hcount : count.val < width.val) (j : Nat) :
    queued (chains.set count chain) (count.val+1) j ↔ queued chains count.val j ∨ j = chain.val := by
  constructor
  · rintro ⟨lane,hlane,hfour,hj⟩
    rw [RustCrypto.BatchNodes.array_set_read chains count chain lane hfour] at hj
    by_cases heq : lane = count.val
    · exact Or.inr (by simpa only [ite_eq_left heq] using hj)
    · left
      refine ⟨lane,by omega,hfour,?_⟩
      simpa only [ite_eq_right heq] using hj
  · rintro (h|h)
    · rcases h with ⟨lane,hlane,hfour,hj⟩
      refine ⟨lane,by omega,hfour,?_⟩
      rw [RustCrypto.BatchNodes.array_set_read chains count chain lane hfour,ite_eq_right (by omega)]
      exact hj
    · refine ⟨count.val,by omega,hcount,?_⟩
      rw [RustCrypto.BatchNodes.array_set_read chains count chain count.val hcount,ite_eq_left rfl]
      exact h

theorem append_bounded (chains : Aeneas.Std.Array Usize width) (count chain : Usize)
    (_hcount : count.val < width.val) (hchain : chain.val < 36)
    (hchains : ∀ j < width.val, (chains[j]!).val < 36) :
    ∀ j < width.val, ((chains.set count chain)[j]!).val < 36 := by
  intro j hj
  rw [RustCrypto.BatchNodes.array_set_read chains count chain j hj]
  split
  · exact hchain
  · exact hchains j hj

end RustCrypto.WotsAvx2

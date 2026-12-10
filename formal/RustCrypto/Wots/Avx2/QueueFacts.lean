module
public import RustCrypto.Wots.Avx2.Queue
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.BatchNodes (width)
set_option maxHeartbeats 300000

/-- A live SIMD group can contain at most one pending hash for each chain. -/
def queueDistinct (chains : Aeneas.Std.Array Usize width) (count : Nat) : Prop :=
  ∀ a < count, ∀ b < count, (chains[a]!).val = (chains[b]!).val → a = b

theorem queue_distinct_zero (chains : Aeneas.Std.Array Usize width) : queueDistinct chains 0 := by
  intro a ha
  omega

theorem queue_distinct_append (chains : Aeneas.Std.Array Usize width) (count scanned : Usize)
    (hcount : count.val < width.val) (hdistinct : queueDistinct chains count.val)
    (hfresh : ¬queued chains count.val scanned.val) :
    queueDistinct (chains.set count scanned) (count.val+1) := by
  intro a ha b hb heq
  rw [RustCrypto.BatchNodes.array_set_read chains count scanned a (show a < width.val by omega),
      RustCrypto.BatchNodes.array_set_read chains count scanned b (show b < width.val by omega)] at heq
  by_cases ea : a = count.val
  · by_cases eb : b = count.val
    · omega
    · have hb' : b < count.val := by omega
      simp only [ite_eq_left ea,ite_eq_right eb] at heq
      exact False.elim (hfresh ⟨b,hb',by omega,heq⟩)
  · by_cases eb : b = count.val
    · have ha' : a < count.val := by omega
      simp only [ite_eq_right ea,ite_eq_left eb] at heq
      exact False.elim (hfresh ⟨a,ha',by omega,heq.symm⟩)
    · simp only [ite_eq_right ea,ite_eq_right eb] at heq
      exact hdistinct a (by omega) b (by omega) heq

theorem queued_succ (chains : Aeneas.Std.Array Usize width) (count j : Nat) (hcount : count < width.val) :
    queued chains (count+1) j ↔ queued chains count j ∨ j = (chains[count]!).val := by
  constructor
  · rintro ⟨lane,hlane,hfour,heq⟩
    by_cases h : lane < count
    · exact Or.inl ⟨lane,h,hfour,heq⟩
    · have he : lane = count := by omega
      exact Or.inr (he ▸ heq)
  · rintro (h|h)
    · rcases h with ⟨lane,hlane,hfour,heq⟩
      exact ⟨lane,by omega,hfour,heq⟩
    · exact ⟨count,by omega,hcount,h⟩

theorem not_queued_future (chains : Aeneas.Std.Array Usize width) (count tail lane : Nat)
    (htail : tail ≤ lane) (hlane : lane < count) (hdistinct : queueDistinct chains count) :
    ¬queued chains tail (chains[lane]!).val := by
  rintro ⟨earlier,hearlier,_,heq⟩
  have he := hdistinct lane hlane earlier (by omega) heq
  omega

end RustCrypto.WotsAvx2

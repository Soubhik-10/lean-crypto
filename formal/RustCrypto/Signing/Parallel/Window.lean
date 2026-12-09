module
public import LeanSphincs.Funs
import all Aeneas.Std.Scalar.Core
import all Aeneas.Std.Scalar.SaturatingOps
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelWindow
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

@[step] theorem usize_saturating_mul_spec (x y : Usize) :
    core.num.Usize.saturating_mul x y ⦃ out => out.val = min (UScalar.max .Usize) (x.val*y.val) ⦄ := by
  simp only [core.num.Usize.saturating_mul,WP.spec_ok,UScalar.val,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hp : 0 < 2^UScalarTy.Usize.numBits := Nat.pow_pos (by decide)
  rw [←UScalar.rMax_eq_max,UScalar.rMax_eq_pow_numBits]
  omega

@[step] theorem u64_saturating_mul_spec (x y : U64) :
    core.num.U64.saturating_mul x y ⦃ out => out.val = min (UScalar.max .U64) (x.val*y.val) ⦄ := by
  simp only [core.num.U64.saturating_mul,WP.spec_ok,UScalar.val,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hp : 0 < 2^UScalarTy.U64.numBits := Nat.pow_pos (by decide)
  rw [←UScalar.rMax_eq_max,UScalar.rMax_eq_pow_numBits]
  omega

@[step] theorem u64_saturating_add_spec (x y : U64) :
    lift (core.num.U64.saturating_add x y) ⦃ out => out.val = min (UScalar.max .U64) (x.val+y.val) ⦄ := by
  simp only [core.num.U64.saturating_add,UScalar.saturating_add,lift,WP.spec_ok,UScalar.val,BitVec.toNat_ofNat]
  apply Nat.mod_eq_of_lt
  have hp : 0 < 2^UScalarTy.U64.numBits := Nat.pow_pos (by decide)
  rw [←UScalar.rMax_eq_max,UScalar.rMax_eq_pow_numBits]
  omega

def capacity (workers : Nat) : Nat := max (workers*256) 1
def windowEnd (start limit workers : Nat) : Nat := min (start+capacity workers*64) limit

theorem capacity_positive (workers : Nat) : 0 < capacity workers := by
  unfold capacity
  omega

/-- The bound is the pinned pool's maximum on 64-bit targets; 32-bit pools have a smaller bound. -/
@[step] theorem counter_window_spec (start limit : U64) (workers : Usize)
    (hstart : start.val ≤ limit.val) (hworkers : workers.val ≤ 65535) :
    lean_sphincs.signing_tasks.counter_window start limit workers ⦃ out =>
      out.1.val = windowEnd start.val limit.val workers.val ∧
      out.2.val = (out.1.val-start.val) ⌈/⌉ 64 ⦄ := by
  unfold lean_sphincs.signing_tasks.counter_window
  simp only [lean_sphincs.signing_tasks.COUNTERS_PER_TASK]
  step with usize_saturating_mul_spec workers 256#usize as ⟨scaled,hscaled⟩
  have hproduct : workers.val*256 ≤ UScalar.max .Usize := by scalar_tac
  have hscaledVal : scaled.val = workers.val*256 := by
    simpa only [Nat.min_eq_right hproduct] using hscaled
  step as ⟨chunks,hchunks⟩
  have hcapacity : chunks.val = capacity workers.val := by
    unfold capacity
    scalar_tac
  have hcapacityBound : capacity workers.val ≤ 16776960 := by unfold capacity; omega
  step as ⟨chunkWord,hchunkWord⟩
  have hchunkVal : chunkWord.val = capacity workers.val := by scalar_tac
  step with u64_saturating_mul_spec chunkWord 64#u64 as ⟨window,hwindow⟩
  have hwindowVal : window.val = capacity workers.val*64 := by
    rw [hwindow,hchunkVal]
    apply Nat.min_eq_right
    scalar_tac
  step with u64_saturating_add_spec start window as ⟨sum,hsum⟩
  step as ⟨last,hlast⟩
  have hlimit : limit.val ≤ UScalar.max .U64 := by scalar_tac
  have hlastVal : last.val = windowEnd start.val limit.val workers.val := by
    unfold windowEnd
    rw [hwindowVal] at hsum
    scalar_tac
  have hspan : start.val ≤ last.val ∧ last.val-start.val ≤ capacity workers.val*64 := by
    rw [hlastVal]
    unfold windowEnd
    omega
  step as ⟨length,hlength⟩
  step with core.num.U64.div_ceil.spec length 64#u64 (by decide) as ⟨countWord,hcountWord⟩
  have hcountBound : countWord.val ≤ 16776960 := by
    rw [hcountWord,Nat.ceilDiv_eq_add_pred_div]
    have hlen : length.val = last.val-start.val := by scalar_tac
    rw [hlen]
    omega
  step as ⟨count,hcount⟩
  refine ⟨hlastVal,?_⟩
  have hfit : countWord.val < 2^UScalarTy.Usize.numBits :=
    UScalar.bound_suffices .Usize _ (by scalar_tac)
  have hcountVal : count.val = countWord.val := by
    rw [hcount,UScalar.cast_val_eq]
    exact Nat.mod_eq_of_lt hfit
  rw [hcountVal,hcountWord]
  simp only [hlength]

theorem window_progress (start limit workers : Nat) (hstart : start < limit) :
    start < windowEnd start limit workers ∧ windowEnd start limit workers ≤ limit := by
  have hp := capacity_positive workers
  unfold windowEnd
  omega

@[step] theorem counter_chunk_spec (start last : U64) (chunk : Usize)
    (hstart : start.val < last.val) (hchunk : chunk.val < (last.val-start.val) ⌈/⌉ 64) :
    lean_sphincs.signing_tasks.counter_chunk start last chunk ⦃ out =>
      out.1.val = start.val+chunk.val*64 ∧ out.2.val = min (out.1.val+64) last.val ∧
      start.val ≤ out.1.val ∧ out.1.val < out.2.val ∧ out.2.val ≤ last.val ⦄ := by
  unfold lean_sphincs.signing_tasks.counter_chunk
  simp only [lean_sphincs.signing_tasks.COUNTERS_PER_TASK]
  have hindex : chunk.val*64 < last.val-start.val := by
    rw [Nat.ceilDiv_eq_add_pred_div] at hchunk
    omega
  step as ⟨index,hindexCast⟩
  have hindexVal : index.val = chunk.val := by scalar_tac
  step as ⟨offset,hoffset⟩
  step as ⟨first,hfirst⟩
  have hfirstVal : first.val = start.val+chunk.val*64 := by scalar_tac
  step with u64_saturating_add_spec first 64#u64 as ⟨sum,hsum⟩
  step as ⟨finish,hfinish⟩
  have hlimit : last.val ≤ UScalar.max .U64 := by scalar_tac
  have hfinishVal : finish.val = min (first.val+64) last.val := by scalar_tac
  refine ⟨hfirstVal,hfinishVal,?_,?_,?_⟩ <;> omega

theorem chunks_adjacent (start index : Nat) :
    start+index*64+64 = start+(index+1)*64 := by omega

end RustCrypto.ParallelWindow

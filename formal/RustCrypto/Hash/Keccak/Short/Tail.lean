module
public import LeanSphincs.Funs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace RustCrypto.ShortHash
open lean_sphincs.hash.batch.hash.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64

@[step] theorem tail_copy_step {n : Usize} (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 n) 2#usize)
    (lane i : Usize) (bytes : Aeneas.Std.Array U8 8#usize)
    (hl : lane.val < 2) (hi : i.val < n.val % 8) :
    call_mut_loop.body inputs lane bytes i ⦃ result =>
      match result with
      | .cont (out, next) => next.val = i.val + 1 ∧
          out.val = bytes.val.set i.val ((inputs[lane.val]!)[n.val / 8 * 8 + i.val]!)
      | .done _ => False ⦄ := by
  have bound : n.val / 8 * 8 + i.val < n.val := by omega
  unfold call_mut_loop.body
  step*
  simp_all [Aeneas.Std.Array.getElem!_Nat_eq]

@[step] theorem tail_copy_done {n : Usize} (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 n) 2#usize)
    (lane i : Usize) (bytes : Aeneas.Std.Array U8 8#usize)
    (hi : n.val % 8 ≤ i.val) :
    call_mut_loop.body inputs lane bytes i ⦃ result => result = .done bytes ⦄ := by
  unfold call_mut_loop.body
  step*


private theorem copy_next (src dst : List U8) (j : Nat) (hs : j < src.length) (hd : j < dst.length) :
    (src.take j ++ dst.drop j).set j src[j] = src.take (j + 1) ++ dst.drop (j + 1) := by
  rw [List.set_eq_take_append_cons_drop, ite_eq_left (by simp; omega)]
  simp [List.drop_append, Nat.min_eq_left (Nat.le_of_lt hs)]
  rw [List.take_succ_eq_append_getElem hs, List.append_assoc]
  rfl

/-- The source loop copies only the remaining message bytes into this lane. -/
@[step] theorem tail_copy_spec {n : Usize} (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 n) 2#usize)
    (lane : Usize) (hl : lane.val < 2) (bytes : Aeneas.Std.Array U8 8#usize) :
    call_mut_loop inputs lane bytes 0#usize ⦃ out =>
      out.val = (List.ofFn fun j : Fin (n.val % 8) => (inputs[lane.val]!)[n.val / 8 * 8 + j.val]!) ++
        bytes.val.drop (n.val % 8) ⦄ := by
  let src := List.ofFn fun j : Fin (n.val % 8) => (inputs[lane.val]!)[n.val / 8 * 8 + j.val]!
  have hs : src.length = n.val % 8 := List.length_ofFn
  unfold call_mut_loop
  apply loop.spec_decr_nat
    (fun s : Aeneas.Std.Array U8 8#usize × Usize => n.val % 8 - s.2.val)
    (fun s => s.2.val ≤ n.val % 8 ∧ s.1.val = src.take s.2.val ++ bytes.val.drop s.2.val)
  · rintro ⟨b, j⟩ ⟨hj, hb⟩
    dsimp only at hj hb
    by_cases hrun : j.val < n.val % 8
    · apply WP.spec_mono (tail_copy_step inputs lane j b hl hrun)
      intro result hr
      cases result with
      | done => exact False.elim hr
      | cont s =>
        rcases s with ⟨b', j'⟩
        rcases hr with ⟨hi, heq⟩
        dsimp only
        rw [hi,heq,hb]
        refine ⟨⟨by omega, ?_⟩, by omega⟩
        have hc := copy_next src bytes.val j.val (by omega) (by simp; omega)
        simpa only [src,List.getElem_ofFn] using hc
    · apply WP.spec_mono (tail_copy_done inputs lane j b (by omega))
      rintro _ rfl
      have he : j.val = n.val % 8 := by omega
      change b.val = src ++ bytes.val.drop (n.val % 8)
      simpa only [he, ←hs,List.take_length] using hb
  · simp

/-- Little-endian final message word with the Keccak delimiter immediately after the payload. -/
def tailWord {n : Usize} (input : Aeneas.Std.Array U8 n) : U64 :=
  core.num.U64.from_le_bytes (.from
    ((List.ofFn fun j : Fin (n.val % 8) => input[n.val / 8 * 8 + j.val]!) ++
      1#u8 :: List.replicate (7 - n.val % 8) 0#u8) (by simp; omega))

@[step] theorem tail_word_spec {n : Usize} (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 n) 2#usize)
    (lane : Usize) (hl : lane.val < 2) :
    call_mut inputs lane ⦃ out => out.1 = tailWord (inputs[lane.val]!) ∧ out.2 = inputs ⦄ := by
  unfold call_mut
  step as ⟨b, hb⟩
  step as ⟨i, hi⟩
  step as ⟨w, hw⟩
  simp only [lift, bind_ok, WP.spec_ok]
  refine ⟨?_, trivial⟩
  unfold tailWord
  congr 1
  apply Aeneas.Std.Array.ext
  rw [hw]
  simp [Aeneas.Std.Array.set, hb, hi]
  have hrem : n.val % 8 < 8 := Nat.mod_lt _ (by decide)
  change (List.drop (n.val % 8) (List.replicate 8 0#u8)).set 0 1#u8 = _
  rw [List.drop_replicate, show 8 - n.val % 8 = (7 - n.val % 8) + 1 by omega, List.replicate_succ]
  rfl

/-- Each independent vector position receives its own input's final word. -/
@[step] theorem tail_array_spec {n : Usize} (inputs : Aeneas.Std.Array (Aeneas.Std.Array U8 n) 2#usize) :
    core.array.from_fn 2#usize (lean_sphincs.hash.batch.hash.closure_1.Insts.CoreOpsFunctionFnMutTupleUsizeU64 n)
      inputs ⦃ words => ∀ lane < 2, words[lane]! = tailWord (inputs[lane]!) ⦄ := by
  apply core.array.from_fn.spec_stateless_getElem! 2#usize _ inputs
    (fun lane word => word = tailWord (inputs[lane]!))
  intro lane hlane
  exact tail_word_spec inputs lane (by simpa using hlane)

end RustCrypto.ShortHash

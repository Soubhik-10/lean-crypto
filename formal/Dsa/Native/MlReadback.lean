module
public import Dsa.MlSigning
public import Dsa.Native.MlGenerated

@[expose] public section
namespace Dsa.Native.MlComposition
open LeanCrypto MlVerdict Dsa.Ml.Wrapper

variable {p : MlParams}

def emitted (t : Signing.Trial p) := Signing.serialize t (pack (p.gammaBits+1))

private theorem chunk {α : Type} (xs : List α) (f : α → Bytes) (width : Nat)
    (size : ∀ x ∈ xs, (f x).length = width) (tail : Bytes) (i : Nat) (lt : i < xs.length) :
    (((xs.flatMap f ++ tail).drop (i*width)).take width) = f xs[i] := by
  induction xs generalizing i with
  | nil => simp at lt
  | cons x xs ih =>
    have len := size x (by simp)
    rw [List.flatMap_cons, List.append_assoc]
    cases i with
    | zero => simp [← len]
    | succ i =>
      rw [Nat.succ_mul, Nat.add_comm, ← List.drop_drop, ← len, List.drop_left, len]
      exact ih (fun y h => size y (by simp [h])) i (by simpa using lt)

theorem bounds (t : Signing.Trial p) (ok : Signing.valid t = true) :
    (∀ i j, (t.z i j).natAbs < 2^p.gammaBits - p.beta) ∧
    (∀ i j, (t.low i j).natAbs < p.gamma2 - p.beta) ∧
    (∀ i j, (t.delta i j).natAbs < p.gamma2) := by
  simp only [Signing.valid, Bool.and_eq_true, List.all_eq_true, decide_eq_true_eq] at ok
  have mem {n} (xs : Fin n → Signing.Poly) (i : Fin n) (j : Fin 256) :
      xs i j ∈ Signing.coefficients xs :=
    List.mem_flatten.mpr ⟨_,List.mem_ofFn.mpr ⟨i,rfl⟩,List.mem_ofFn.mpr ⟨j,rfl⟩⟩
  exact ⟨fun i j => ok.1.1.1 _ (mem _ i j), fun i j => ok.1.1.2 _ (mem _ i j),
    fun i j => ok.1.2 _ (mem _ i j)⟩

theorem payload (profile : Profile p) (t : Signing.Trial p) (ok : Signing.valid t = true) :
    (emitted t).length = expected p ∧ (emitted t).take p.challengeBytes = t.challenge.toList ∧
    MlHints.parseRows (hints p (emitted t)).1 0 (hints p (emitted t)).2 = some (Signing.rows t) := by
  obtain ⟨eq,len,rows⟩ := Signing.writer profile t ok
  rw [emitted, eq]
  refine ⟨len, ?_, rows⟩
  simp only [Signing.serialize, List.append_assoc, List.take_left' t.challenge.length_toList]

theorem decoded (profile : Profile p) (t : Signing.Trial p) (ok : Signing.valid t = true)
    (i : Fin p.ell) : decodedResponse p (emitted t) i.val = List.ofFn (t.z i) := by
  let w := p.gammaBits+1
  let f := fun xs => (pack w xs).map Nat.toUInt8
  have bits : p.gammaBits = 17 ∨ p.gammaBits = 19 := by
    rcases profile with rfl|rfl <;> decide
  have width : Supported w := by unfold Supported w; omega
  have packed (xs) (hx : xs ∈ Signing.responseRows t) :
      (f xs).length = responseWidth p ∧ unpack w ((f xs).map UInt8.toNat) = xs := by
    obtain ⟨row,rfl⟩ := List.mem_ofFn.mp hx
    have fit : ∀ x ∈ List.ofFn (fun j => (((2^p.gammaBits : Nat) : Int)-t.z row j).toNat),
        x < 2^w := by
      intro x mem
      obtain ⟨j,rfl⟩ := List.mem_ofFn.mp mem
      have bound := (bounds t ok).1 row j
      rw [show w = p.gammaBits+1 by rfl, Nat.pow_succ]
      omega
    obtain ⟨size, small, read⟩ := packed_polynomial w width _ List.length_ofFn fit
    constructor
    · unfold f
      rw [List.length_map, size]
      unfold responseWidth w
      omega
    · unfold f
      simp only [List.map_map, Function.comp_def]
      rw [List.map_congr_left (g := id) (fun x hx =>
        show x.toUInt8.toNat = x from Nat.mod_eq_of_lt (small x hx)), List.map_id]
      exact read
  rw [← response_refines p bits _ (payload profile t ok).1 i.val i.isLt]
  let tail := Signing.padded t ++ Signing.counts 0 (Signing.rows t)
  have bytes : emitted t = t.challenge.toList ++ ((Signing.responseRows t).flatMap f ++ tail) := by
    simp only [emitted,Signing.serialize,List.map_flatMap,List.append_assoc,f,w,tail]
  have lt : i.val < (Signing.responseRows t).length := by
    rw [Signing.responseRows, List.length_ofFn]
    exact i.isLt
  have part := chunk (Signing.responseRows t) f (responseWidth p)
    (fun xs hx => (packed xs hx).1) tail i.val lt
  have read := (packed _ (List.getElem_mem lt)).2
  simp only [response,bytes,← List.drop_drop,List.drop_left' t.challenge.length_toList,part]
  unfold w at read
  rw [read]
  simp only [Signing.responseRows, List.getElem_ofFn, List.map_ofFn]
  apply congrArg List.ofFn
  funext j
  have b := (bounds t ok).1 i j
  change ((2^p.gammaBits : Nat) : Int) - (((2^p.gammaBits : Nat) : Int) - t.z i j).toNat = t.z i j
  omega

theorem admissible_output (profile : Profile p) (t : Signing.Trial p)
    (ok : Signing.valid t = true) : admissible p (emitted t) = true := by
  obtain ⟨len,_,rows⟩ := payload profile t ok
  apply (admissible_iff p _ _ _ (MlVerdict.layout profile) _ len).mpr
  refine ⟨⟨_, MlHints.parse_iff.mp rows⟩, ?_⟩
  intro i hi x hx
  rw [decoded profile t ok ⟨i,hi⟩] at hx
  obtain ⟨j,rfl⟩ := List.mem_ofFn.mp hx
  exact (bounds t ok).1 _ _

theorem hint_output (profile : Profile p) (t : Signing.Trial p) (ok : Signing.valid t = true)
    (i : Fin p.k) (j : Fin 256) :
    j.val.toUInt8 ∈ hintRow p (emitted t) i.val ↔ t.bits i j = true := by
  simp only [hintRow, (payload profile t ok).2.2, Option.getD_some, Signing.rows,
    List.getElem?_ofFn, dite_eq_left i.isLt, Signing.positions, List.mem_map, List.mem_filter]
  constructor
  · rintro ⟨k,⟨_,hk⟩,eq⟩
    have h := congrArg UInt8.toNat eq
    simp at h
    exact Fin.ext h ▸ hk
  · exact fun h => ⟨j,⟨List.mem_finRange j,h⟩,rfl⟩

end Dsa.Native.MlComposition

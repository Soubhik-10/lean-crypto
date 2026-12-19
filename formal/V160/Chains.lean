module
public import V160.Roots
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.digits Spec.chain Spec.wotsCounter
  Spec.ATTEMPTS Spec.secrets Spec.wotsSecrets Spec.wotsPk
set_option maxHeartbeats 500000

private theorem chain_length (p : Bytes) (l t k j : Nat) (x : Bytes) (hx : x.length = 20)
    (a b : Nat) : (run (Spec.chain p l t k j x a b)).length = 20 := by
  rw [Spec.chain, run_foldlM]
  generalize List.range' a (b-a) = steps
  induction steps using List.reverseRecOn with
  | nil => exact hx
  | append_singleton xs h _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact th_length _ _ _

private theorem chain_split (p : Bytes) (l t k j : Nat) (x : Bytes) (d : Nat)
    (hd : d ≤ Spec.W-1) :
    run (Spec.chain p l t k j (run (Spec.chain p l t k j x 0 d)) d (Spec.W-1)) =
      run (Spec.chain p l t k j x 0 (Spec.W-1)) := by
  simp only [Spec.chain, run_foldlM, Nat.sub_zero, ← List.foldl_append]
  rw [show List.range' 0 d ++ List.range' d (Spec.W - 1 - d) = List.range' 0 (Spec.W-1) by
    simpa only [Nat.zero_add, Nat.add_sub_of_le hd] using
      (List.range'_append_1 (s := 0) (m := d) (n := Spec.W-1-d))]

private theorem counter_ok (p : Bytes) (l t k : Nat) (m : Bytes)
    (n start c : Nat) (x : List Nat)
    (h : run (Spec.wotsCounter p l t k m n start) = some (c,x)) :
    run (Spec.digits p l t k m (Spec.be 4 c)) = x ∧ x.sum = Spec.T := by
  induction n generalizing start with
  | zero => rw [Spec.wotsCounter, run_pure] at h; contradiction
  | succ n ih =>
    rw [Spec.wotsCounter, run_bind] at h
    split at h
    · rw [run_pure] at h
      cases h
      exact ⟨rfl, by assumption⟩
    · exact ih _ h

private theorem digit_bound (p : Bytes) (l t k : Nat) (m c : Bytes) (i : Nat) :
    (run (Spec.digits p l t k m c)).getD i 0 ≤ Spec.W-1 := by
  rw [Spec.digits, run_bind, run_pure, List.getD_eq_getElem?_getD, List.getElem?_map]
  cases (List.range Spec.V)[i]? with
  | none => exact Nat.zero_le _
  | some j =>
    simp only [Option.map_some, Option.getD_some, Spec.W]
    omega

private theorem wots_recover (p : Bytes) (l t k : Nat) (m : Bytes) (starts : List Bytes)
    (hlen : starts.length = Spec.V) (hs : Fixed 20 starts)
    (c : Nat) (x : List Nat)
    (hx : run (Spec.digits p l t k m (Spec.be 4 c)) = x) (ht : x.sum = Spec.T) :
    let sig := Spec.be 4 c ++ (starts.zipIdx.map fun (v, i) =>
      run (Spec.chain p l t k i v 0 (x.getD i 0))).flatten
    sig.length = 804 ∧ run (Spec.wotsPkFromSig p l t k m sig) =
      some (run (Spec.th p (Spec.adrs l t Spec.WOTS_PK k)
        (starts.zipIdx.map fun (v,i) => run (Spec.chain p l t k i v 0 (Spec.W-1))).flatten)) := by
  let values := starts.zipIdx.map fun (v, i) => run (Spec.chain p l t k i v 0 (x.getD i 0))
  have hv : Fixed 20 values := by
    intro v hh
    obtain ⟨⟨a,i⟩,hi,rfl⟩ := List.mem_map.mp hh
    have ha : a ∈ starts := by
      simpa [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hi
    exact chain_length _ _ _ _ _ _ (hs a ha) _ _
  have hc : (Spec.be 4 c).length = 4 := by simp [Spec.be]
  constructor
  · rw [List.length_append, hc, hv.length]
    simp [values, hlen, Spec.V]
  · rw [Spec.wotsPkFromSig, run_bind, take_field hc, hx, ite_eq_right (by simp [ht])]
    rw [drop_field hc, show Spec.N = 20 from rfl, hv.decode (by decide),
        run_bind, run_mapM, run_map]
    have he : (values.zipIdx.map fun (v,i) => run (Spec.chain p l t k i v (x.getD i 0) (Spec.W-1))) =
        (starts.zipIdx.map fun (v,i) => run (Spec.chain p l t k i v 0 (Spec.W-1))) := by
      apply List.ext_getElem
      · simp [values]
      · intro i hi hj
        simp only [values, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
        apply chain_split
        exact hx ▸ digit_bound p l t k m (Spec.be 4 c) i
    rw [he]

theorem wots_roundtrip (p s : Bytes) (l t k : Nat) (m sig : Bytes)
    (h : run (Spec.wotsSign p s l t k m) = some sig) :
    sig.length = 804 ∧ run (Spec.wotsPkFromSig p l t k m sig) =
      some (run (Spec.wotsPk p s l t k)) := by
  rw [Spec.wotsSign,run_bind] at h
  cases hx : run (Spec.wotsCounter p l t k m Spec.ATTEMPTS 0) with
  | none => rw [hx] at h; exact absurd h (by simp [run_pure])
  | some found =>
    rcases found with ⟨c,x⟩
    obtain ⟨hd, ht⟩ := counter_ok _ _ _ _ _ _ _ _ _ hx
    simp only [hx, run_bind, run_mapM, run_pure, Option.some.injEq] at h
    subst sig
    simp only [Spec.wotsPk, run_bind, run_mapM, Spec.wotsSecrets]
    have hs := secrets_shape p s Spec.V (Spec.adrs l t Spec.WOTS_PRF k)
    exact wots_recover p l t k m _ hs.1 hs.2 c x hd ht

end V160

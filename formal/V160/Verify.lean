module
public import V160.Digest
@[expose] public section

namespace V160
open leanSphincs HashSig Sphincs
set_option maxHeartbeats 400000
attribute [local irreducible] run keccak th climb wotsLeaf digits position

private theorem chunks_prefix (xs : Bytes) (n k : Nat) (hn : 0 < n)
    (h : n*k ≤ xs.length) :
    Spec.chunks (xs.take (n*k)) n = chunks k n xs := by
  rw [chunks_eq _ n k (by simp [h]) hn]
  unfold chunks
  apply List.map_congr_left
  intro i hi
  rw [List.drop_take, List.take_take, Nat.min_eq_left]
  have := Nat.mul_le_mul_left n (show i+1 ≤ k from List.mem_range.mp hi)
  rw [Nat.mul_succ] at this
  omega

private theorem opening_size (s : Signature) (b : Bytes) (hb : b ∈ s.forsOpenings) :
    b.length = 220 := by
  obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hb
  have hi' : i < 17 := List.mem_range.mp hi
  simp only [List.length_take, List.length_drop, Vector.length_toList]
  change min 220 (6772 - 20 - 220*i) = 220
  omega

theorem fors_eq (p : Bytes) (tree leaf : Nat) (indices : List Nat) (s : Signature) :
    run (Spec.forsPkFromSig p tree leaf indices ((s.bytes.toList.drop 20).take 3740)) =
      forsKey p tree leaf indices s.forsOpenings := by
  have hop : Spec.chunks ((s.bytes.toList.drop 20).take 3740) ((Spec.A+1)*Spec.N) =
      s.forsOpenings := chunks_prefix _ 220 17 (by decide)
        (by rw [List.length_drop, Vector.length_toList]; decide)
  simp only [Spec.forsPkFromSig, hop, run_bind, run_mapM, run_th, forsKey]
  congr 2
  apply List.map_congr_left
  rintro ⟨⟨i, b⟩, j⟩ hj
  have hb : b ∈ s.forsOpenings := by
    have eq := congrArg Prod.snd (List.mem_zipIdx hj).2.2
    simp only [List.getElem_zip] at eq
    rw [eq]
    exact List.getElem_mem _
  have hp := chunks_eq (b.drop Spec.N) Spec.N Spec.A
    (by rw [List.length_drop, opening_size s b hb]; decide) (by decide)
  simp only [run_climb, Spec.forsNode, run_th, hp]
  rfl

theorem wots_eq (p : Bytes) (l t k : Nat) (m sig : Bytes) (h : 804 ≤ sig.length) :
    run (Spec.wotsPkFromSig p l t k m (sig.take 804)) =
      let x := digits p l t k m (sig.take 4)
      if x.sum ≠ targetSum then none else
        some (wotsLeaf p l t k chainLength x (chunks chainCount valueBytes (sig.drop 4))) := by
  have hc : Spec.chunks ((sig.take 804).drop 4) Spec.N = chunks chainCount valueBytes (sig.drop 4) := by
    rw [List.drop_take]
    exact chunks_prefix _ 20 40 (by decide) (by rw [List.length_drop]; omega)
  rw [Spec.wotsPkFromSig, run_bind, digits_eq, List.take_take, Nat.min_eq_left (by decide : 4 ≤ 804)]
  simp only [show Spec.T = targetSum from rfl]
  split
  · rw [run_pure]
  · simp only [run_bind, run_mapM, run_chain, run_map, run_th, hc, wotsLeaf]
    rfl

theorem layer_eq (p : Bytes) (index l : Nat) (m sig : Bytes) (h : sig.length = layerBytes l) :
    run (Spec.verifyLayer p index l m sig) = layerRoot p index l m sig := by
  have hl : sig.length = 804 + layerHeights.getD l 0 * 20 := h
  have hc : Spec.chunks (sig.drop (4 + Spec.V * Spec.N)) Spec.N =
      chunks (layerHeights.getD l 0) valueBytes (sig.drop (4 + chainCount * valueBytes)) := by
    apply chunks_eq
    · rw [List.length_drop, hl]
      change 20 * _ = _ - 804
      omega
    · decide
  rw [Spec.verifyLayer, position_eq, run_bind]
  have hw := wots_eq p l (position index l).1 (position index l).2 m sig (by omega)
  rw [show 4 + Spec.V * Spec.N = 804 from rfl, hw, layerRoot]
  dsimp only
  by_cases bad : (digits p l (position index l).1 (position index l).2 m (sig.take 4)).sum ≠ targetSum
  · rw [ite_eq_left bad, ite_eq_left bad]
    exact run_pure _
  · rw [show 4 + Spec.V * Spec.N = 804 from rfl] at hc
    simp only [bad, ite_false, run_map, run_climb, Spec.treeNode, run_th, hc]
    rfl

private theorem layer_size (s : Signature) (i : Nat) (hi : i < 3) :
    (s.layer i).length = layerBytes i := by
  rw [Signature.layer, List.length_take, List.length_drop, Vector.length_toList]
  have : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases this with rfl | rfl | rfl <;> decide

theorem verify_typed (pk : PublicKey) (m : Message) (s : Signature) :
    run (Spec.verify pk.bytes.toList m.bytes.toList s.bytes.toList) = verify pk m s := by
  have size : signatureByteCount = Spec.SIG := rfl
  have h2 : ((s.bytes.toList.drop 3760).drop 904).drop 904 = s.layer 2 := by
    change _ = (s.bytes.toList.drop 5568).take 1204
    rw [List.drop_drop, List.drop_drop, List.take_of_length_le (by
      rw [List.length_drop, Vector.length_toList]; decide)]
  have h0 : (s.bytes.toList.drop 3760).take 904 = s.layer 0 := rfl
  have h1 : ((s.bytes.toList.drop 3760).drop 904).take 904 = s.layer 1 := by
    rw [List.drop_drop]
    rfl
  rw [Spec.verify, ite_eq_right (by simp only [Vector.length_toList, size]; decide)]
  simp only [run_bind, digest_eq, position_eq, show Spec.N = 20 from rfl,
    show Spec.K * (Spec.A+1) * 20 = 3740 from rfl, show 20 + 3740 = 3760 from rfl,
    show 4 + Spec.V * 20 + 5 * 20 = 904 from rfl, h0, h1, h2, fors_eq,
    verify, show List.range layerHeights.length = [0,1,2] from rfl,
    show pk.bytes.toList.take 20 = pk.seed from rfl,
    show pk.bytes.toList.drop 20 = pk.root from rfl,
    show s.bytes.toList.take 20 = s.randomizer from rfl]
  generalize messageDigest s.randomizer pk.seed pk.root m = pair
  rcases pair with ⟨index, indices⟩
  simp only [List.foldlM_cons, List.foldlM_nil]
  rw [layer_eq _ _ _ _ _ (layer_size s 0 (by decide))]
  have step_some (x : Bytes) (f : Bytes → Option Bytes) : (some x >>= f) = f x := rfl
  cases layerRoot pk.seed index 0 _ (s.layer 0) with
  | none => exact run_pure _
  | some x =>
    rw [step_some, run_bind, layer_eq _ _ _ _ _ (layer_size s 1 (by decide))]
    cases layerRoot pk.seed index 1 x (s.layer 1) with
    | none => exact run_pure _
    | some y =>
      rw [step_some, run_bind, layer_eq _ _ _ _ _ (layer_size s 2 (by decide))]
      cases layerRoot pk.seed index 2 y (s.layer 2) <;> exact run_pure _

/-- Extend the typed VM verdict to arbitrary byte slices without truncation or padding. -/
def verifyBytes (pk m s : Bytes) : Bool :=
  if h : pk.length = 40 ∧ m.length = 40 ∧ s.length = signatureByteCount then
    verify ⟨⟨pk.toArray, by simp [h.1]⟩⟩ ⟨⟨m.toArray, by simp [h.2.1]⟩⟩
      ⟨⟨s.toArray, by simp [h.2.2]⟩⟩
  else false

theorem verify_slices (pk m s : Bytes) :
    run (Spec.verify pk m s) = verifyBytes pk m s := by
  unfold verifyBytes
  split
  · rw [← verify_typed]
    simp only [Vector.toList_mk]
  · rename_i bad
    have h : pk.length ≠ 2 * Spec.N ∨ m.length ≠ Spec.MSG_LEN ∨ s.length ≠ Spec.SIG := by
      change pk.length ≠ 40 ∨ m.length ≠ 40 ∨ s.length ≠ signatureByteCount
      tauto
    rw [Spec.verify, ite_eq_left h, run_pure]

end V160

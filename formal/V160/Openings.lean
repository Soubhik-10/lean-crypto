module
public import V160.Roots
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.climb Spec.secrets Spec.th
set_option maxHeartbeats 700000

private def opening (p s : Bytes) (t k i c : Nat) : Bytes × Bytes :=
  let f := Spec.forsNode p t k c
  let keys := run (Spec.secrets p s (2^Spec.A) (Spec.adrs 0 t Spec.FORS_PRF k 0 (c*2^Spec.A)))
  let leaves := keys.zipIdx.map fun (x,j) => run (f 0 j x)
  let rows := run (Spec.merkle f Spec.A leaves)
  ((rows.getD Spec.A []).getD 0 [], keys.getD i [] ++ (path rows i Spec.A).flatten)

private def recover (p : Bytes) (t k i c : Nat) (b : Bytes) : Bytes :=
  let f := Spec.forsNode p t k c
  run (Spec.climb f (run (f 0 i (b.take Spec.N))) i (Spec.chunks (b.drop Spec.N) Spec.N))

private theorem opening_ok (p s : Bytes) (t k i c : Nat) (hi : i < 2^Spec.A) :
    let pair := opening p s t k i c
    pair.2.length = 220 ∧ recover p t k i c pair.2 = pair.1 := by
  let f := Spec.forsNode p t k c
  let keys := run (Spec.secrets p s (2^Spec.A) (Spec.adrs 0 t Spec.FORS_PRF k 0 (c*2^Spec.A)))
  let leaves := keys.zipIdx.map fun (x,j) => run (f 0 j x)
  let rows := run (Spec.merkle f Spec.A leaves)
  have shape : keys.length = 2^Spec.A ∧ Fixed 20 keys := secrets_shape _ _ _ _
  have key := shape.2.get i (by omega)
  have ln : leaves.length = 2^Spec.A := by simp [leaves, shape.1]
  have hf (a b : Nat) (x : Bytes) : (run (f a b x)).length = 20 := th_length _ _ _
  have hu : Fixed 20 leaves := by
    intro x hx
    obtain ⟨⟨v,j⟩,_,rfl⟩ := List.mem_map.mp hx
    exact hf _ _ _
  obtain ⟨hp, he⟩ := climb_path f leaves i Spec.A hi ln hu hf
  have hleaf : leaves.getD i [] = run (f 0 i (keys.getD i [])) := by
    rw [read_at _ _ _ (by omega), read_at keys _ _ (by omega)]
    simp only [leaves, List.getElem_map, List.getElem_zipIdx, Nat.zero_add]
  change (keys.getD i [] ++ (path rows i Spec.A).flatten).length = 220 ∧
    recover p t k i c (keys.getD i [] ++ (path rows i Spec.A).flatten) = (rows.getD Spec.A []).getD 0 []
  constructor
  · rw [List.length_append, key, hp.length]
    simp [path, Spec.A]
  · rw [recover, show Spec.N = 20 from rfl, take_field key, drop_field key, hp.decode (by decide)]
    rw [hleaf] at he
    exact he

private theorem fold_pairs {α : Type} (f : α → Bytes × Bytes) (xs : List α) (a b : Bytes) :
    xs.foldl (fun acc x => (acc.1 ++ (f x).1, acc.2 ++ (f x).2)) (a,b) =
      (a ++ (xs.map (fun x => (f x).1)).flatten, b ++ (xs.map (fun x => (f x).2)).flatten) := by
  induction xs generalizing a b with
  | nil => simp
  | cons x xs ih => simp [List.foldl_cons, ih, List.append_assoc]

theorem fors_roundtrip (p s : Bytes) (t k : Nat) (indices : List Nat)
    (hn : indices.length = Spec.K) (hi : ∀ i ∈ indices, i < 2^Spec.A) :
    let pair := run (Spec.forsSign p s t k indices)
    pair.2.length = 3740 ∧ run (Spec.forsPkFromSig p t k indices pair.2) = pair.1 := by
  let parts (x : Nat × Nat) := opening p s t k x.1 x.2
  let roots := indices.zipIdx.map fun x => (parts x).1
  let blocks := indices.zipIdx.map fun x => (parts x).2
  have good : Fixed 220 blocks := by
    intro x hx
    obtain ⟨⟨i,j⟩,hh,rfl⟩ := List.mem_map.mp hx
    have he : i ∈ indices := by
      simpa [List.zipIdx_map_fst] using List.mem_map_of_mem (f := Prod.fst) hh
    exact (opening_ok p s t k i j (hi i he)).1
  have rebuild : ((indices.zip blocks).zipIdx.map fun ((i,b),c) => recover p t k i c b) = roots := by
    apply List.ext_getElem
    · simp [roots,blocks]
    intro j hj hj'
    simp only [roots,blocks,List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add]
    exact (opening_ok _ _ _ _ _ _ (hi _ (List.getElem_mem _))).2
  have sign : run (Spec.forsSign p s t k indices) =
      (run (Spec.th p (Spec.adrs 0 t Spec.FORS_ROOTS k) roots.flatten), blocks.flatten) := by
    rw [Spec.forsSign, run_bind, run_foldlM]
    have fold := fold_pairs parts indices.zipIdx [] []
    simp only [List.nil_append] at fold
    simp only [run_bind, run_pure, run_mapM]
    simp only [List.append_assoc]
    exact congrArg (fun y : Bytes × Bytes =>
      (run (Spec.th p (Spec.adrs 0 t Spec.FORS_ROOTS k) y.1), y.2)) fold
  rw [sign]
  constructor
  · rw [good.length]; simp [blocks, hn, Spec.K]
  · rw [Spec.forsPkFromSig, run_bind, run_mapM, show (Spec.A+1)*Spec.N = 220 from rfl,
        good.decode (by decide)]
    simp only [run_bind]
    unfold recover at rebuild
    rw [rebuild]

end V160

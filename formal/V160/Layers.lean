module
public import V160.Chains
@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.chain Spec.randomizer
  Spec.forsSign Spec.position Spec.secrets Spec.wotsCounter Spec.wotsSign Spec.wotsPkFromSig
  Spec.signLayer Spec.verifyLayer Spec.ATTEMPTS Spec.climb
set_option maxHeartbeats 750000

def xmss (p s : Bytes) (l t h : Nat) :=
  run (Spec.merkle (Spec.treeNode p l t) h
    ((List.range (2^h)).map fun j => run (Spec.wotsPk p s l t j)))

private theorem xmss_path (p s : Bytes) (l t h i : Nat) (hi : i < 2^h) :
    let rows := xmss p s l t h
    Fixed 20 (path rows i h) ∧
      run (Spec.climb (Spec.treeNode p l t) (run (Spec.wotsPk p s l t i)) i (path rows i h)) =
        (rows.getD h []).getD 0 [] := by
  let leaves := (List.range (2^h)).map fun j => run (Spec.wotsPk p s l t j)
  have hl : leaves.length = 2^h := by simp [leaves]
  have hu : Fixed 20 leaves := by
    intro x hx
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hx
    rw [Spec.wotsPk, run_bind, run_bind]
    exact th_length _ _ _
  have ht := climb_path (Spec.treeNode p l t) leaves i h hi hl hu (fun _ _ _ => th_length _ _ _)
  have he : leaves.getD i [] = run (Spec.wotsPk p s l t i) := by
    rw [read_at _ _ _ (by omega)]
    simp only [leaves, List.getElem_map, List.getElem_range]
  rw [he] at ht
  exact ht

/-- At the top of the kept subtree every subsequent sibling is on the right. -/
private theorem climb_append (f : Parent) (v : Bytes) (i : Nat) (xs ys : List Bytes)
    (hi : i < 2^xs.length) :
    run (Spec.climb f v i (xs ++ ys)) =
      ys.zipIdx.foldl (fun a x => run (f (xs.length + x.2 + 1) 0 (a ++ x.1)))
        (run (Spec.climb f v i xs)) := by
  rw [Spec.climb, run_foldlM, Spec.climb, run_foldlM, List.zipIdx_append, List.foldl_append,
    Nat.zero_add, List.zipIdx_eq_map_add (l := ys), List.foldl_map]
  have hz (j : Nat) : i / 2^(xs.length + j) = 0 :=
    Nat.div_eq_of_lt (hi.trans_le (Nat.pow_le_pow_right (by decide) (by omega)))
  simp only [Nat.add_assoc, hz, Nat.zero_mod, ↓reduceIte]

def TopKey (sk : Spec.SecretKey) : Prop :=
  sk.b = 10 ∧ sk.kept = xmss sk.P sk.S 2 0 10 ∧
    sk.surrogates.length = 10 ∧ Fixed 20 sk.surrogates ∧
    sk.root = sk.surrogates.zipIdx.foldl
      (fun v x => run (Spec.treeNode sk.P 2 0 (10 + x.2 + 1) 0 (v ++ x.1)))
      ((sk.kept.getD 10 []).getD 0 [])

theorem keygen_top (s : Bytes) :
    TopKey (run (Spec.keygen s Spec.Profile.standard.b)).2 := by
  rw [Spec.keygen]
  simp only [show Spec.Profile.standard.b = 10 from rfl, show 20 - 10 = 10 from rfl,
    ite_eq_left (by decide : 10 < 20), run_bind, run_pure, run_mapM, run_foldlM]
  exact ⟨rfl, rfl, (secrets_shape _ _ _ _).1, (secrets_shape _ _ _ _).2, rfl⟩

private theorem verify_path (p s : Bytes) (index l : Nat) (m w : Bytes) (xs : List Bytes)
    (hw : run (Spec.wotsSign p s l (Spec.position index l).1 (Spec.position index l).2 m) = some w)
    (hx : Fixed 20 xs) :
    let (t,i) := Spec.position index l
    w.length = 804 ∧ run (Spec.verifyLayer p index l m (w ++ xs.flatten)) =
      some (run (Spec.climb (Spec.treeNode p l t) (run (Spec.wotsPk p s l t i)) i xs)) := by
  obtain ⟨hw',hr⟩ := wots_roundtrip _ _ _ _ _ _ _ hw
  refine ⟨hw', ?_⟩
  simp only [Spec.verifyLayer, run_bind, show 4 + Spec.V * 20 = 804 from rfl,
    take_field hw', drop_field hw', hr, show Spec.N = 20 from rfl, hx.decode (by decide), run_map]

theorem signed_layer (sk : Spec.SecretKey) (index l : Nat) (m sig root : Bytes)
    (hk : TopKey sk) (hi : index < 2^30) (hkpt : (Spec.position index 2).2 < 2^sk.b)
    (hl : l < 3) (h : run (Spec.signLayer sk index l m) = some (sig,root)) :
    sig.length = 804 + 20 * Spec.LAYERS.getD l 0 ∧
      run (Spec.verifyLayer sk.P index l m sig) = some root ∧ (l = 2 → root = sk.root) := by
  simp only [Spec.signLayer, run_bind] at h
  cases hw : run (Spec.wotsSign sk.P sk.S l (Spec.position index l).1 (Spec.position index l).2 m) with
  | none => simp only [hw, run_pure] at h; contradiction
  | some w =>
    by_cases low : l < 2
    · let i := (Spec.position index l).2
      let t := (Spec.position index l).1
      let ht := Spec.LAYERS.getD l 0
      have hi' : i < 2^ht := by
        unfold i Spec.position
        exact Nat.mod_lt _ (by positivity)
      obtain ⟨hx, he⟩ := xmss_path sk.P sk.S l t ht i hi'
      obtain ⟨len, hv⟩ := verify_path _ _ _ _ _ _ _ hw hx
      rw [he] at hv
      simp only [hw, ite_eq_left low, run_bind, run_mapM, run_pure] at h
      cases h
      refine ⟨?_, hv, by omega⟩
      change (w ++ (path (xmss sk.P sk.S l t ht) i ht).flatten).length = _
      rw [List.length_append, len, hx.length]
      simp [path, ht]
    · obtain rfl : l = 2 := by omega
      obtain ⟨hb, hkept, hn, hu, hr⟩ := hk
      rw [hb] at hkpt
      have ht : (Spec.position index 2).1 = 0 := by
        unfold Spec.position
        change index / 1024 / 1048576 = 0
        omega
      obtain ⟨hx, he⟩ := xmss_path sk.P sk.S 2 0 10 _ hkpt
      rw [← hkept] at hx he
      let xs := path sk.kept (Spec.position index 2).2 10
      have hlx : xs.length = 10 := by simp [xs, path]
      have full : Fixed 20 (xs ++ sk.surrogates) := by
        simpa only [Fixed, List.forall_mem_append] using And.intro hx hu
      obtain ⟨len, hv⟩ := verify_path _ _ _ _ _ _ _ hw full
      rw [ht, climb_append _ _ _ _ _ (by rwa [hlx]), he, hlx, ← hr, List.flatten_append,
        ← List.append_assoc] at hv
      simp only [hw, ite_eq_right low, run_pure, hb] at h
      cases h
      refine ⟨?_, hv, fun _ => rfl⟩
      change (w ++ xs.flatten ++ sk.surrogates.flatten).length = 1204
      rw [List.length_append, List.length_append, len, hx.length, hu.length, hn, hlx]

private theorem top_root_length (p : Bytes) (nodes : List Bytes) (h : nodes.length = 10)
    (initial : Bytes) :
    (nodes.zipIdx.foldl (fun v pair =>
      run (Spec.treeNode p 2 0 (10 + pair.2 + 1) 0 (v ++ pair.1))) initial).length = 20 := by
  have hn : nodes.zipIdx ≠ [] := by
    intro e
    have := congrArg List.length e
    simp [h] at this
  generalize nodes.zipIdx = path at hn ⊢
  induction path using List.reverseRecOn with
  | nil => contradiction
  | append_singleton xs b _ =>
    rw [List.foldl_append, List.foldl_cons, List.foldl_nil]
    exact th_length _ _ _

/-- The standard-profile reference builds a 40-byte public key with the
    20-byte public seed first, including for the pruned top tree. -/
theorem keygen_fields (seed : Vector UInt8 32) :
    let (pk, sk) := run (Spec.keygen seed.toList Spec.Profile.standard.b)
    pk = sk.P ++ sk.root ∧ pk.length = 40 ∧ sk.P.length = 20 ∧ sk.root.length = 20 ∧
      sk.prf.length = 32 ∧ sk.b = 10 ∧ sk.surrogates.length = 10 ∧ sk.S = seed.toList := by
  have hsur (p : Bytes) : (run (Spec.secrets p seed.toList 10 (Spec.adrs 2 0 Spec.SURROGATE))).length = 10 :=
    (secrets_shape _ _ _ _).1
  rw [Spec.keygen]
  simp only [show Spec.Profile.standard.b = 10 from rfl, show 20 - 10 = 10 from rfl,
    ite_eq_left (by decide : 10 < 20), run_bind, run_pure, run_foldlM, hsur,
    top_root_length _ _ (hsur _), List.length_append, List.length_take, List.length_drop, shake_length]
  repeat' constructor

end V160

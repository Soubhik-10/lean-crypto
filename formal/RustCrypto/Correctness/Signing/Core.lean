module
public import RustCrypto.Signing.Full.Model
public import RustCrypto.Correctness.Trees
public import RustCrypto.Correctness.Wots
public import RustCrypto.Keygen.KeyGen
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.BuildRoot RustCrypto.TopCache
local notation "π" => LeanVM.Semantics.keccakF1600

theorem top_tree_zero (idx : Nat) (hi : idx < 2^28) : (position idx 2).1 = 0 := by
  change idx / 1024 / 262144 = 0
  rw [Nat.div_div_eq_div_mul]
  exact Nat.div_eq_of_lt hi

private theorem upper_fold (P : Bytes) (i : Nat) (hi : i < 1024) (siblings : List Bytes) (z : Nat) (v : Bytes) :
    (siblings.zipIdx (10+z)).foldlM (m := Id) (fun v (s,h) => treeNode (m := Id) π P 2 0 (h+1)
      (i/2^(h+1)) (if i/2^h%2=0 then v++s else s++v)) v =
    (siblings.zipIdx z).foldlM (m := Id) (fun v (s,h) => treeNode (m := Id) π P 2 0 (10+h+1) 0 (v++s)) v := by
  induction siblings generalizing z v with
  | nil => rfl
  | cons s ss ih =>
    have hz (n : Nat) (hn : 10 ≤ n) : i/2^n = 0 := Nat.div_eq_of_lt
      (Nat.lt_of_lt_of_le hi (Nat.pow_le_pow_right (n := 2) (by decide) hn))
    simp only [List.zipIdx_cons,List.foldlM_cons,Bind.bind,hz (10+z) (by omega),hz (10+(z+1)) (by omega),
      Nat.zero_mod,ite_true, Nat.add_assoc]
    exact ih (z+1) _

private theorem surrogate_size (P S : Bytes) (s : Bytes) (hs : s ∈ surrogateBytes P S) : s.length = 18 := by
  obtain ⟨i,hi,h⟩ := List.mem_iff_getElem.mp hs
  have hc : i < 8 := by simpa only [surrogate_count] using hi
  have hr := Implementation.Shake256.read_secret π P S (address 2 0 AddressType.surrogate) 8 ⟨i,hc⟩
  rw [←h,List.getElem_eq_getD [],surrogateBytes,←hr]
  exact Implementation.Shake256.read_length _ _ _

private theorem top_path (key : SigningKey) (i : Nat) (hi : i < 1024) :
    let p := xmssPath key 2 0 10 i ++ surrogateBytes key.publicSeed key.seed
    (∀ x ∈ p, x.length = 18) ∧ p.length = 18 ∧
    climb (m := Id) (treeNode (m := Id) π key.publicSeed 2 0)
      (wotsPublicKey (m := Id) π key.publicSeed key.seed 2 0 i) i p = canonicalRoot key := by
  obtain ⟨hs,hc⟩ := xmss_fold_path key 2 0 10 i hi
  let p := xmssPath key 2 0 10 i
  have hl : p.length = 10 := by simp [p,xmssPath]
  have hsur := surrogate_count key.publicSeed key.seed
  refine ⟨?_,?_,?_⟩
  · intro x hx
    rcases List.mem_append.mp hx with hx|hx
    · exact hs x hx
    · exact surrogate_size _ _ x hx
  · change (p ++ _).length = _
    rw [List.length_append,hl,hsur]
  · unfold climb at hc ⊢
    rw [List.zipIdx_append,List.foldlM_append]
    change ((surrogateBytes key.publicSeed key.seed).zipIdx (0+p.length)).foldlM (m := Id) _ _ = _
    rw [hl]
    rw [hc]
    rw [upper_fold key.publicSeed i hi _ 0]
    unfold canonicalRoot surrogateFold
    rw [List.take_of_length_le (by simp [hsur])]

private theorem verify_layer_path (key : SigningKey) (idx layer : Nat) (msg w : Bytes) (path : List Bytes)
    (hl : w.length = 652) (hp : ∀ p ∈ path, p.length = 18)
    (hw : wotsPublicKeyFromSignature (m := Id) π key.publicSeed layer
      (position idx layer).1 (position idx layer).2 msg w =
      some (wotsPublicKey (m := Id) π key.publicSeed key.seed layer (position idx layer).1 (position idx layer).2)) :
    verifyLayer (m := Id) π key.publicSeed idx layer msg (w ++ path.flatten) =
    some (climb (m := Id) (treeNode (m := Id) π key.publicSeed layer (position idx layer).1)
      (wotsPublicKey (m := Id) π key.publicSeed key.seed layer (position idx layer).1 (position idx layer).2)
      (position idx layer).2 path) := by
  have ht : (w ++ path.flatten).take 652 = w := by simp [hl]
  have hd : (w ++ path.flatten).drop 652 = path.flatten := by simp [hl]
  simp only [verifyLayer,Bind.bind,Functor.map,chainCount,valueBytes,Nat.reduceMul,Nat.reduceAdd,ht,hd,
    hw,chunks_flatten path 18 (by decide) hp]

attribute [local irreducible] Sphincs.wotsPublicKey Sphincs.merkleLevels in
theorem layer_signature_root (secret : SecretKey) (idx layer : Nat) (msg : Bytes) (limit : Nat) (out : Bytes × Bytes)
    (hi : idx < 2^28) (hland : (position idx 2).2 < 1024) (hl : layer < 3)
    (h : FullSign.layerWithLimit (KeyGen.derived secret) idx layer msg limit = some out) :
    out.1.length = (if layer = 2 then 976 else 742) ∧
    verifyLayer (m := Id) π (KeyGen.derived secret).publicSeed idx layer msg out.1 = some out.2 ∧
    (layer = 2 → out.2 = (KeyGen.derived secret).root) := by
  let key := KeyGen.derived secret
  let t := (position idx layer).1
  let i := (position idx layer).2
  unfold FullSign.layerWithLimit at h
  cases hw : Implementation.wotsSignWithLimit π key.publicSeed key.seed layer t i msg limit with
  | none =>
    change (Option.bind (Implementation.wotsSignWithLimit π key.publicSeed key.seed layer t i msg limit) _) = _ at h
    rw [hw] at h
    contradiction
  | some w =>
    obtain ⟨hlen,hrec⟩ := otsLeaf_findCounter _ _ _ _ _ _ _ _ hw
    change (Option.bind (Implementation.wotsSignWithLimit π key.publicSeed key.seed layer t i msg limit) _) = _ at h
    rw [hw] at h
    by_cases lower : layer < 2
    · have hh : layerHeights.getD layer 0 = 5 := by rcases (show layer=0 ∨ layer=1 by omega) with rfl|rfl <;> rfl
      have hb : i < 2^5 := by simp only [i,position,hh]; exact Nat.mod_lt _ (by decide)
      let p := xmssPath key layer t 5 i
      have hlp : p.length = 5 := by simp [p,xmssPath]
      obtain ⟨hs,hroot⟩ := xmss_fold_path key layer t 5 i hb
      simp only [Option.bind,topLayer,lower,ite_true,Option.pure_def,BuildRoot.mapM_id,Option.some.injEq] at h
      change (w ++ (xmssPath key layer t (layerHeights.getD layer 0) i).flatten,
        levelNode (treeLevels key layer t (layerHeights.getD layer 0)) (layerHeights.getD layer 0) 0) = out at h
      rw [hh] at h
      change (w ++ p.flatten,levelNode (treeLevels key layer t 5) 5 0) = out at h
      subst out
      refine ⟨?_,(verify_layer_path key idx layer msg w p hlen hs hrec).trans (congrArg some hroot),by omega⟩
      simp only [List.length_append,hlen,fields_length p 18 hs,hlp,ite_eq_right (by omega : layer ≠ 2)]
    · have eq : layer = 2 := by omega
      subst layer
      have ht : t = 0 := top_tree_zero idx hi
      obtain ⟨hseed,_,_,hk,hkept,hsur,hroot,_⟩ := KeyGen.keygen_fields secret
      change key.seed = _ at hseed
      rw [←hseed] at hsur
      let p := xmssPath key 2 0 10 i ++ surrogateBytes key.publicSeed key.seed
      obtain ⟨hs,hlp,hclimb⟩ := top_path key i hland
      change p.length = 18 at hlp
      simp only [Option.bind,topLayer,Nat.lt_irrefl,ite_false,Option.pure_def,Option.some.injEq,hk,hkept,hsur] at h
      change (w ++ (xmssPath key 2 0 10 i).flatten ++ (surrogateBytes key.publicSeed key.seed).flatten,key.root) = out at h
      have hout : (w ++ p.flatten,key.root) = out := by simpa only [p,List.flatten_append,List.append_assoc] using h
      clear h
      subst out
      refine ⟨?_,?_,fun _ => rfl⟩
      · simp only [ite_true,List.length_append,hlen,fields_length p 18 hs,hlp]
      · refine (verify_layer_path key idx 2 msg w p hlen hs hrec).trans ?_
        rw [show (position idx 2).1 = 0 from ht]
        exact congrArg some (hclimb.trans hroot.symm)

end RustCrypto.CanonicalCorrectness

module
public import RustCrypto.Correctness.Merkle
public import RustCrypto.Fors.Signing.Full
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.BuildRoot RustCrypto.ForsPrimitives
local notation "π" => LeanVM.Semantics.keccakF1600

def xmssPath (key : SigningKey) (l t h i : Nat) : List Bytes :=
  (List.range h).map (fun z => levelNode (treeLevels key l t h) z (siblingIndex i z))

theorem xmss_fold_path (key : SigningKey) (l t h i : Nat) (hi : i < 2^h) :
    let path := xmssPath key l t h i
    (∀ p ∈ path, p.length = 18) ∧
    climb (m := Id) (treeNode (m := Id) π key.publicSeed l t)
      (wotsPublicKey (m := Id) π key.publicSeed key.seed l t i) i path =
      levelNode (treeLevels key l t h) h 0 := by
  let leaf := wotsPublicKey (m := Id) π key.publicSeed key.seed l t
  let parent := treeNode (m := Id) π key.publicSeed l t
  let value := fun z => merkleNode leaf parent z (siblingIndex i z)
  have hp : xmssPath key l t h i = (List.range h).map value := by
    apply List.map_congr_left
    intro z hz
    have hstep := List.mem_range.mp hz
    exact tree_levels_at _ _ _ _ _ _ (by omega) (sibling_in_range _ _ _ hstep hi)
  dsimp only
  rw [hp]
  constructor
  · intro node hn
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hn
    cases z with
    | zero => exact hash_length _ _ _
    | succ z => exact hash_length _ _ _
  · rw [climb_path leaf parent i h,Nat.div_eq_of_lt hi]
    exact (tree_levels_root key l t h).symm

/-- Each release FORS opening reconstructs its own tree root, including leaf ordering. -/
theorem tree_recover_open (key : SigningKey) (idx : Nat) (t : Fin 16) (l : Fin 1024) :
    let r := ForsSigning.treeParts key idx t l
    (ForsSigning.encoded r).length = 198 ∧
      ForsBatch.recoverOpening key.publicSeed idx t l (ForsSigning.encoded r) = r.1 := by
  let leaf := ForsSigning.leafValue key idx t
  let parent := ForsSigning.parentValue key idx t
  let sibling := fun z => merkleNode leaf parent z (siblingIndex l.val z)
  let chosen := (treeSecrets key idx t).getD l.val []
  have hsecret : chosen.length = 18 := by
    rw [show chosen = _ from (Implementation.Shake256.read_secret π key.publicSeed key.seed
      (secretAddress idx t) 1024 l).symm]
    exact Implementation.Shake256.read_length _ _ _
  have hn (z : Nat) : (sibling z).length = 18 := by
    cases z with
    | zero => exact hash_length _ _ _
    | succ z => exact hash_length _ _ _
  have hp : List.ofFn (n := 10) (fun z => sibling z.val) = (List.range 10).map sibling := by
    apply List.ext_getElem
    · simp
    · intro i hi hj
      simp only [List.getElem_ofFn,List.getElem_map,List.getElem_range]
  let path := (List.range 10).map sibling
  have hsize : ∀ x ∈ path, x.length = 18 := by
    intro x hx
    obtain ⟨z,_,rfl⟩ := List.mem_map.mp hx
    exact hn z
  dsimp only
  rw [ForsSigning.open_recursive]
  change (chosen ++ (List.ofFn (n:=10) (fun z => sibling z.val)).flatten).length = 198 ∧
    ForsBatch.recoverOpening key.publicSeed idx t l (chosen ++ (List.ofFn (n:=10) (fun z => sibling z.val)).flatten) =
      merkleNode leaf parent 10 0
  rw [hp]
  constructor
  · simp only [List.length_append,hsecret,List.length_flatten,List.map_map,Function.comp_def,hn]
    decide
  · have ht : (chosen ++ path.flatten).take 18 = chosen := by simp [hsecret]
    have hd : (chosen ++ path.flatten).drop 18 = path.flatten := by simp [hsecret]
    dsimp only [ForsBatch.recoverOpening]
    rw [ht,hd,chunks_flatten path 18 (by decide) hsize]
    have h := climb_path leaf parent l.val 10
    rw [Nat.div_eq_of_lt (show l.val < 2^10 from l.isLt)] at h
    exact h

/-- Concatenating the 16 exact openings and recovering them in order yields the signing root. -/
theorem fors_recover_sign (key : SigningKey) (idx : Nat) (indices : List Nat)
    (hc : indices.length = 16) (hb : ∀ i ∈ indices, i < 1024) :
    let t := (position idx 0).1
    let l := (position idx 0).2
    let r := forsSign (m := Id) π key.publicSeed key.seed t l indices
    r.2.length = 3168 ∧ forsPublicKeyFromSignature (m := Id) π key.publicSeed t l indices r.2 = r.1 := by
  let parts := fun (e : Nat × Nat) => ForsSigning.treeParts key idx e.2 e.1
  let rows := indices.zipIdx.map parts
  let openings := rows.map ForsSigning.encoded
  have good (e : Nat × Nat) (he : e ∈ indices.zipIdx) :
      (ForsSigning.encoded (parts e)).length = 198 ∧
      ForsBatch.recoverOpening key.publicSeed idx e.2 e.1 (ForsSigning.encoded (parts e)) = (parts e).1 := by
    have ht := List.snd_lt_add_of_mem_zipIdx he
    exact tree_recover_open key idx ⟨e.2,by omega⟩ ⟨e.1,hb e.1 (List.fst_mem_of_mem_zipIdx he)⟩
  have hw : ∀ o ∈ openings, o.length = 198 := by
    intro o ho
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp ho
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hr
    exact (good e he).1
  have hl : openings.length = 16 := by simp [openings,rows,hc]
  have hlen : openings.flatten.length = 3168 := by
    rw [List.length_flatten,show openings.map List.length = List.replicate 16 198 by
      apply List.ext_getElem
      · simp [hl]
      · intro i hi hj
        simp only [List.getElem_map,List.getElem_replicate]
        exact hw _ (List.getElem_mem ..)]
    decide
  let recover := fun (e : (Nat × Bytes) × Nat) =>
    ForsBatch.recoverOpening key.publicSeed idx e.2 e.1.1 e.1.2
  have hr : (indices.zip openings).zipIdx.map recover = rows.map Prod.fst := by
    apply List.ext_getElem
    · simp [rows,hl,hc]
    · intro i hi hj
      have hi' : i < indices.length := by simpa [hc,hl] using hi
      have hem := List.getElem_mem (l := indices.zipIdx) (n := i) (by simpa using hi')
      simp only [List.getElem_zipIdx,Nat.zero_add] at hem
      have hp := good (indices[i],i) hem
      simpa only [recover,openings,rows,List.getElem_map,List.getElem_zipIdx,List.getElem_zip,Nat.zero_add] using hp.2
  dsimp only
  rw [ForsSigning.release_rows]
  change openings.flatten.length = 3168 ∧ forsPublicKeyFromSignature (m := Id) π key.publicSeed
    (position idx 0).1 (position idx 0).2 indices openings.flatten = _
  refine ⟨hlen,?_⟩
  unfold forsPublicKeyFromSignature
  change tweakableHash (m := Id) π _ _ (Id.run ((indices.zip (Sphincs.chunks openings.flatten 198)).zipIdx.mapM
    (m := Id) recover)).flatten = _
  rw [chunks_flatten openings 198 (by decide) hw,List.idRun_mapM]
  change tweakableHash (m := Id) π _ _ ((indices.zip openings).zipIdx.map recover).flatten = _
  rw [hr]
  rfl

end RustCrypto.CanonicalCorrectness

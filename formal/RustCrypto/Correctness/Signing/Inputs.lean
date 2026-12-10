module
public import RustCrypto.Correctness.Merkle
public import RustCrypto.Keygen.KeyGen
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs
local notation "π" => LeanVM.Semantics.keccakF1600

private theorem digest_bounds (rho P root msg : Bytes) :
    let d := messageDigest (m := Id) π rho P root msg
    d.1 < 2^28 ∧ d.2.length = 16 ∧ ∀ i ∈ d.2, i < 1024 := by
  unfold messageDigest
  dsimp only [Bind.bind,Pure.pure]
  refine ⟨by omega,by simp [forsTreeCount],?_⟩
  intro i hi
  obtain ⟨c,_,rfl⟩ := List.mem_map.mp hi
  exact Nat.mod_lt _ (by decide)

attribute [local irreducible] messageDigest

theorem randomizer_spec (sk : SigningKey) (msg : Bytes) (attempts start : Nat)
    (rho : Bytes) (idx : Nat) (indices : List Nat)
    (h : randomizer (m := Id) π sk msg attempts start = some (rho,idx,indices)) :
    rho.length = 18 ∧ messageDigest (m := Id) π rho sk.publicSeed sk.root msg = (idx,indices) ∧
    (position idx topLayer).2 < 2^sk.keptHeight ∧ idx < 2^28 ∧ indices.length = 16 ∧ ∀ i ∈ indices, i < 1024 := by
  induction attempts generalizing start with
  | zero => cases h
  | succ n ih =>
    rw [randomizer] at h
    simp only [Bind.bind,Pure.pure] at h
    cases hd : messageDigest (m := Id) π (bigEndian valueBytes start) sk.publicSeed sk.root msg with
    | mk index fields =>
      rw [hd] at h
      dsimp only at h
      split at h <;> rename_i hpos
      · cases h
        have hb := digest_bounds (bigEndian valueBytes start) sk.publicSeed sk.root msg
        rw [hd] at hb
        exact ⟨by simp [bigEndian,valueBytes],hd,hpos,hb⟩
      · exact ih _ h

theorem generated_key (secret : SecretKey) :
    let key := KeyGen.derived secret
    (keygen (m := Id) π secret).1.bytes.toList = key.publicSeed ++ key.root ∧
      key.publicSeed.length = 18 ∧ key.root.length = 18 := by
  let key := KeyGen.derived secret
  change _ = key.publicSeed ++ key.root ∧ key.publicSeed.length = 18 ∧ key.root.length = 18
  obtain ⟨_,hseed,_,_,_,_,hroot,hpub⟩ := KeyGen.keygen_fields secret
  have H (xs : Bytes) : (shake (m := Id) π xs 50).length = 50 := by
    simpa only [shake,Implementation.Shake256.read,Implementation.Shake256.finalize,Nat.zero_add,List.drop_zero]
      using Implementation.Shake256.read_length π (Implementation.Shake256.finalize xs) 50
  have hp : key.publicSeed.length = 18 := by rw [hseed,List.length_take,H]; decide
  have hr : key.root.length = 18 := by
    rw [hroot,TopCache.canonicalRoot,TopCache.fold_next _ _ _ 7 (by decide)]
    exact hash_length _ _ _
  let v : Vector UInt8 36 := ⟨(key.publicSeed ++ key.root).toArray,by simp [hp,hr]⟩
  have hv : v.toList = key.publicSeed ++ key.root := by simp [v]
  refine ⟨?_,hp,hr⟩
  rw [hpub,←hv,KeyGen.pk_bytes]

end RustCrypto.CanonicalCorrectness

module
public import RustCrypto.Correctness.Merkle
public import RustCrypto.Wots.Prf
public import Implementation.Algorithms
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.WotsEthlib
local notation "π" => LeanVM.Semantics.keccakF1600

theorem chain_append (P : Bytes) (l t e i : Nat) (x : Bytes) (d : Nat) (hd : d ≤ 15) :
    chain (m := Id) π P l t e i (chain (m := Id) π P l t e i x 0 d) d 15 =
      chain (m := Id) π P l t e i x 0 15 := by
  unfold chain
  rw [Nat.sub_zero,Nat.sub_zero,← Nat.add_sub_of_le hd,← List.range'_append_1 (s := 0)]
  simp

private theorem signed_length (P S : Bytes) (l t e : Nat) (stop : Nat → Nat) (i : Fin 36) :
    (signedNode P S l t e stop i).length = 18 := by
  have hm := Implementation.Shake256.read_secret π P S (address l t AddressType.wotsPrf e) 36 i
  have h : ((wotsSecrets (m := Id) π P S l t e).getD i.val []).length = 18 := by
    rw [wotsSecrets,show chainCount = 36 from rfl,←hm]
    exact Implementation.Shake256.read_length _ _ _
  unfold signedNode chain
  rw [Nat.sub_zero]
  cases stop i.val with
  | zero => exact h
  | succ n =>
    rw [List.range'_1_concat,List.foldlM_append]
    exact hash_length _ _ _

attribute [local irreducible] digits wotsCounter chain tweakableHash

private theorem counter_valid (P : Bytes) (l t e : Nat) (M : Bytes) (tries start c : Nat) (ds : List Nat)
    (hs : wotsCounter (m := Id) π P l t e M tries start = some (c,ds)) :
    digits (m := Id) π P l t e M (bigEndian 4 c) = ds ∧ ds.sum = targetSum := by
  rw [←Implementation.search_eq_wotsCounter] at hs
  have hv := (Implementation.search_some_spec _ _ _ _ _ hs).2.2.1
  dsimp only at hv
  split at hv
  · simp only [Option.some.injEq] at hv
    exact ⟨hv,hv ▸ ‹_ = targetSum›⟩
  · contradiction

private theorem under_end (P : Bytes) (l t e i : Nat) (M c : Bytes) :
    (digits (m := Id) π P l t e M c).getD i 0 ≤ 15 := by
  rw [Implementation.digits_eq]
  simp only [Implementation.digitsOfHash,List.getD_eq_getElem?_getD,List.getElem?_map]
  by_cases hi : i < chainCount
  · simp only [List.getElem?_range hi,Option.map_some,Option.getD_some]
    omega
  · simp [List.getElem?_eq_none (by simpa using Nat.le_of_not_gt hi : (List.range chainCount).length ≤ i)]

/-- A successful bounded WOTS search opens every chain at the digit encoded by the counter. -/
theorem otsLeaf_findCounter (P S : Bytes) (l t e : Nat) (M : Bytes) (limit : Nat) (sig : Bytes)
    (h : Implementation.wotsSignWithLimit π P S l t e M limit = some sig) :
    sig.length = 652 ∧ wotsPublicKeyFromSignature (m := Id) π P l t e M sig =
      some (wotsPublicKey (m := Id) π P S l t e) := by
  unfold Implementation.wotsSignWithLimit at h
  cases hs : wotsCounter (m := Id) π P l t e M limit 0 with
  | none => simp [hs] at h
  | some pair =>
    rcases pair with ⟨c,ds⟩
    obtain ⟨hd,hgood⟩ := counter_valid P l t e M limit 0 c ds hs
    let opened := signedNode P S l t e (fun i => ds.getD i 0)
    let values := List.ofFn opened
    have hv : ∀ x ∈ values, x.length = 18 := by
      intro x hx
      obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hx
      exact signed_length _ _ _ _ _ _ _
    have hl : ∀ i, (opened i).length = 18 := signed_length _ _ _ _ _ _
    have hfour : (bigEndian 4 c).length = 4 := by simp [bigEndian]
    rw [hs] at h
    have hk := key_values P S l t e (fun i => ds.getD i 0)
    change some (bigEndian 4 c ++ List.flatten _) = some sig at h
    replace h := Option.some.inj h
    rw [hk] at h
    change bigEndian 4 c ++ values.flatten = sig at h
    subst sig
    constructor
    · simp only [List.length_append,hfour,values,List.length_flatten,List.map_ofFn,Function.comp_def,hl]
      decide
    · have htake : (bigEndian 4 c ++ values.flatten).take 4 = bigEndian 4 c := by simp [hfour]
      have hdrop : (bigEndian 4 c ++ values.flatten).drop 4 = values.flatten := by simp [hfour]
      unfold wotsPublicKeyFromSignature wotsPublicKey
      simp only [Bind.bind,Pure.pure,Functor.map,htake,hd,hgood,ne_eq,not_true_eq_false,ite_false,hdrop,
        valueBytes,chunks_flatten values 18 (by decide) hv]
      rw [key_values P S l t e (fun _ => chainLength - 1)]
      apply congrArg some
      apply congrArg (tweakableHash (m := Id) π P (address l t AddressType.wotsPublicKey e))
      apply congrArg List.flatten
      rw [show (values.zipIdx.mapM (m := Id) _) = _ from List.idRun_mapM]
      apply List.ext_getElem
      · simp [values]
      · intro i hi hj
        simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add,values,List.getElem_ofFn,Id.run,opened,signedNode]
        apply chain_append
        rw [←hd]
        exact under_end _ _ _ _ _ _ _

end RustCrypto.CanonicalCorrectness

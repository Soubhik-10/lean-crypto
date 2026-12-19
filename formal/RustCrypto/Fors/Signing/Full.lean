module
public import RustCrypto.Fors.Signing.Loop
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.ForsPrimitives
open Sphincs (SigningKey Bytes)
set_option maxRecDepth 4096

abbrev canonicalSign (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :=
  Sphincs.forsSign (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed
    (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 (Implementation.digestFields (native d).toList).2

private def addOpening (key : SigningKey) (idx : Nat) (acc : Bytes × Bytes) (item : Nat × Nat) :
    Id (Bytes × Bytes) :=
  let r := treeParts key idx item.2 item.1
  (acc.1 ++ r.1, acc.2 ++ r.2.1 ++ r.2.2.flatten)

private theorem collect_openings (key : SigningKey) (idx : Nat) (xs : List (Nat × Nat)) (acc : Bytes × Bytes) :
    xs.foldlM (m := Id) (addOpening key idx) acc =
      (acc.1 ++ xs.flatMap (fun e => (treeParts key idx e.2 e.1).1),
       acc.2 ++ xs.flatMap (fun e => encoded (treeParts key idx e.2 e.1))) := by
  induction xs generalizing acc with
  | nil => simp
  | cons e xs ih => simp only [List.foldlM_cons,Bind.bind,ih,addOpening,encoded,List.flatMap_cons,List.append_assoc]

private theorem mapM_id {α β : Type} (xs : List α) (f : α → β) : xs.mapM (m := Id) f = xs.map f :=
  List.idRun_mapM

private theorem release_fold (key : SigningKey) (idx : Nat) (indices : List Nat) :
    Sphincs.forsSign (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed
      (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 indices =
      (match indices.zipIdx.foldlM (m := Id) (addOpening key idx) ([],[]) with
      | (roots,sig) => (Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed
        (Sphincs.address 0 (Sphincs.position idx 0).1 Sphincs.AddressType.forsRoots (Sphincs.position idx 0).2) roots,sig)) := by
  unfold Sphincs.forsSign
  simp only [Bind.bind,Pure.pure,mapM_id]
  rfl

private theorem rows_eq (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :
    (Implementation.digestFields (native d).toList).2.zipIdx.map (fun e => treeParts key idx e.2 e.1) =
      (rows key idx d).toList := by
  let indices := (Implementation.digestFields (native d).toList).2
  let fetch := fun (e : Nat × Nat) => treeParts key idx e.2 e.1
  have hl : indices.length = 16 := by simp [indices,Implementation.digestFields,Sphincs.forsTreeCount]
  change indices.zipIdx.map fetch = _
  apply List.ext_getElem
  · rw [List.length_map,List.length_zipIdx,hl,Vector.length_toList]; rfl
  · intro i hi hj
    have hib : i < 16 := by simpa only [List.length_map,List.length_zipIdx,hl] using hi
    have hii : i < indices.length := by omega
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add,fetch,rows,Vector.getElem_toList]
    change _ = (Vector.ofFn (reference key idx d) : Vector _ 16)[i]'hib
    rw [Vector.getElem_ofFn,reference,leafIndex]
    apply congrArg (treeParts key idx i)
    change indices[i] = ForsDigest.selected d i
    rw [ForsDigest.selected_eq d i hib, getElem!_pos indices i hii]

theorem release_rows (key : SigningKey) (idx : Nat) (indices : List Nat) :
    let rows := indices.zipIdx.map (fun e => treeParts key idx e.2 e.1)
    Sphincs.forsSign (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed key.seed
      (Sphincs.position idx 0).1 (Sphincs.position idx 0).2 indices =
      (Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed
        (Sphincs.address 0 (Sphincs.position idx 0).1 Sphincs.AddressType.forsRoots (Sphincs.position idx 0).2)
        (rows.flatMap Prod.fst), rows.flatMap encoded) := by
  rw [release_fold,collect_openings]
  simp only [List.nil_append,List.flatMap_map]

set_option maxHeartbeats 1200000 in
private theorem canonical (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :
    canonicalSign key idx d =
      (Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed
        (Sphincs.address 0 (Sphincs.position idx 0).1 Sphincs.AddressType.forsRoots (Sphincs.position idx 0).2)
        (rootsPrefix key idx d 16), encodedPrefix key idx d 16) := by
  have h := release_rows key idx (Implementation.digestFields (native d).toList).2
  dsimp only at h
  rw [rows_eq] at h
  have hr := LeanCrypto.OrderedPrefix.prefix_full (rows key idx d) Prod.fst
  have hs := LeanCrypto.OrderedPrefix.prefix_full (rows key idx d) encoded
  exact h.trans (congrArg₂ Prod.mk (congrArg _ hr.symm) hs.symm)

attribute [local irreducible] encoded reference encodedPrefix Sphincs.forsSign in
theorem encoded_length (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :
    (canonicalSign key idx d).2.length = 3168 := by
  have h : ((List.ofFn (fun t => encoded (reference key idx d t))).flatten).length = 3168 := by
    simp only [List.length_flatten,List.map_ofFn,Function.comp_def,opening_length]
    decide
  have hp := congrArg List.length (encoded_full key idx d)
  have hs := congrArg (fun v : Bytes × Bytes => v.2.length) (canonical key idx d)
  exact Eq.trans (α := Nat) hs (Eq.trans (α := Nat) hp h)

private theorem instance_iff (a : Address) (seed : Node) (idx : Nat) :
    ForsForest.instanceFrame a seed idx ↔ frame a seed idx := by
  unfold frame ForsForest.instanceFrame
  simp [ForsForest.instanceHead, typedKeyHead, headBytes, treePrefix, List.take_append, List.take_of_length_le,
    List.append_assoc]

/-- The production signer emits the statement's 16 openings and compresses all roots in order. -/
theorem sign_statement (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize)
    (a : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (out : Slice U8)
    (hlen : 3168 ≤ out.val.length) (hf : frame a seed idx) (hpk : nativeNode seed = key.publicSeed)
    (hsk : asBytes secret.val = key.seed) :
    lean_sphincs.fors.sign a secret d (stepWord (Sphincs.position idx 0).2) out ⦃ res =>
      nativeNode res.1 = (canonicalSign key idx d).1 ∧ frame res.2.1 seed idx ∧
      asBytes res.2.2.val = (canonicalSign key idx d).2 ++
        (asBytes out.val).drop 3168 ⦄ := by
  rw [canonical]
  unfold lean_sphincs.fors.sign
  simp only [lean_sphincs.fors.FORS_PUBLIC_KEY]
  let pair := stepWord (Sphincs.position idx 0).2
  step with WotsSource.domain_spec a 4#u32 pair as ⟨scopedAddress,hs⟩
  have hp : scopedAddress.val.take 40 = ForsForest.instanceHead seed idx Sphincs.AddressType.forsRoots := by
    rw [hs]
    exact ForsForest.domain_header a seed idx Sphincs.AddressType.forsRoots ((instance_iff ..).mpr hf)
  have hf' := (instance_iff ..).mp (ForsForest.instance_frame scopedAddress seed idx Sphincs.AddressType.forsRoots hp)
  step with accumulator_spec scopedAddress as ⟨roots,hr⟩
  step with loop_spec key idx d scopedAddress seed secret out roots hlen hf' hpk hsk as ⟨next,buffer,hashed,hnext,hbytes,hinput⟩
  simp only [alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec (RustCrypto.digest hashed) as ⟨root,hroot⟩
  refine ⟨?_,hnext,?_⟩
  · rw [nativeNode,native_list,hroot,truncated_digest]
    rw [hr,hp] at hinput
    change _ = (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 _).take 18
    change (Sphincs.keccak (m := Id) LeanVM.Semantics.keccakF1600 (asBytes hashed)).take 18 = _
    rw [hinput]
    simp only [asBytes,ForsForest.instanceHead,key_head_native]
    rw [show (native seed).toList = key.publicSeed from hpk]
  · exact hbytes

end RustCrypto.ForsSigning

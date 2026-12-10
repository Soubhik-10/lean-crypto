module
public import RustCrypto.Tree.Primitives
public import RustCrypto.Hash.Secrets
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.TopCache
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge RustCrypto.AddressBridge

abbrev Surrogates := Aeneas.Std.Array Node 8#usize

def surrogateBytes (P S : Sphincs.Bytes) : List Sphincs.Bytes :=
  Sphincs.secrets (m := Id) LeanVM.Semantics.keccakF1600 P S 8 (Sphincs.address 2 0 Sphincs.AddressType.surrogate)

theorem surrogate_count (P S : Sphincs.Bytes) : (surrogateBytes P S).length = 8 := by
  have hl (input : Sphincs.Bytes) : (HashSig.OverPermutation.shake256 (m := Id) LeanVM.Semantics.keccakF1600 input 144).length = 144 := by
    simpa only [Implementation.Shake256.read, Implementation.Shake256.finalize, Nat.zero_add, List.drop_zero]
      using Implementation.Shake256.read_length LeanVM.Semantics.keccakF1600 (Implementation.Shake256.finalize input) 144
  change ((List.range (((HashSig.OverPermutation.shake256 (m := Id) LeanVM.Semantics.keccakF1600 _ 144).length + 18 - 1) / 18)).map _).length = 8
  rw [List.length_map, List.length_range, hl]

def surrogateFold (P : Sphincs.Bytes) (siblings : List Sphincs.Bytes) (root : Sphincs.Bytes) (count : Nat) : Sphincs.Bytes :=
  (siblings.zipIdx.take count).foldlM (m := Id) (fun v (s,j) =>
    Sphincs.treeNode LeanVM.Semantics.keccakF1600 P 2 0 (10+j+1) 0 (v ++ s)) root

private theorem fold_next (P S root : Sphincs.Bytes) (i : Nat) (hi : i < 8) :
    surrogateFold P (surrogateBytes P S) root (i+1) = Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 P 2 0
      (10+i+1) 0 (surrogateFold P (surrogateBytes P S) root i ++ (surrogateBytes P S).getD i []) := by
  have hb : i < (surrogateBytes P S).length := by rw [surrogate_count]; exact hi
  have hz : i < (surrogateBytes P S).zipIdx.length := by simpa only [List.length_zipIdx] using hb
  unfold surrogateFold
  rw [List.take_succ_eq_append_getElem hz, List.foldlM_append, List.getElem_zipIdx, List.getD_eq_getElem _ _ hb, Nat.zero_add]
  rfl

def stream (P S : Sphincs.Bytes) (i : Nat) : lean_sphincs.hash.SecretReader :=
  ⟨P ++ Sphincs.address 2 0 Sphincs.AddressType.surrogate ++ S, 18*i⟩

def validPrefix (array : Surrogates) (P S : Sphincs.Bytes) (i : Nat) : Prop :=
  ∀ j < i, nativeNode (array[j]!) = (surrogateBytes P S).getD j []

private theorem take_step (address : Address) (pk root : Node) (S : Sphincs.Bytes) (array : Surrogates) (i : Usize)
    (hi : i.val < 8) (hf : TreePrimitives.frame address pk 2 0) :
    lean_sphincs.tree.top_root_loop.body address root (stream (nativeNode pk) S i.val) array i ⦃ out =>
      match out with
      | .done _ => False
      | .cont (next,value,reader,nodes,j) => j.val = i.val+1 ∧ TreePrimitives.frame next pk 2 0 ∧
        reader = stream (nativeNode pk) S (i.val+1) ∧
        nativeNode value = Sphincs.treeNode (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode pk) 2 0
          (10+i.val+1) 0 (nativeNode root ++ (surrogateBytes (nativeNode pk) S).getD i.val []) ∧
        (validPrefix array (nativeNode pk) S i.val → validPrefix nodes (nativeNode pk) S (i.val+1)) ⦄ := by
  unfold lean_sphincs.tree.top_root_loop.body
  have hlen : array.to_slice.len = 8#usize := by apply UScalar.eq_of_val_eq; simp
  have hrun : i < 8#usize := by scalar_tac
  simp only [lift, bind_ok, hlen, ite_eq_left hrun, alloy_primitives.bits.fixed.FixedBytes.new, lean_sphincs.params.KEPT_HEIGHT]
  simp only [stream]
  step with secret_reader_take_digest (nativeNode pk) S (Sphincs.address 2 0 Sphincs.AddressType.surrogate) 8 ⟨i.val,hi⟩ as ⟨s,nextReader,hs,hr⟩
  step as ⟨updated, hu⟩
  step as ⟨i2,h2⟩
  step as ⟨i3,h3⟩
  step as ⟨newAddress,ha⟩
  have hh : (UScalar.cast .U32 i3).val = 10+i.val+1 := by simp only [UScalar.cast_val_eq]; scalar_tac
  have hc : newAddress = positioned address (UScalar.cast .U32 i3) 0#u32 := by
    apply Aeneas.Std.Array.ext
    simpa only [positioned, Aeneas.Std.Array.from_val] using ha
  step as ⟨child,hchild⟩
  have he : child = s := by
    rw [hu] at hchild
    simpa [Aeneas.Std.Array.set_val_eq, List.getElem_set_self] using hchild
  have head := TreePrimitives.position_head address pk 2 0 (UScalar.cast .U32 i3) 0#u32 hf
  step with hash_parent_statement_spec newAddress root child false (nativeNode pk)
    (Sphincs.address 2 0 Sphincs.AddressType.tree 0 (10+i.val+1) 0)
    (by rw [hc, head, key_head_native, hh]; rfl) as ⟨value,after,hvalue,hframe⟩
  step as ⟨j,hj⟩
  refine ⟨hj,?_,hr,?_,?_⟩
  · have h := congrArg (List.take 32) (hframe.trans (hc ▸ head))
    simpa [TreePrimitives.frame, List.take_take, typedKeyHead, headBytes, List.take_append,
      List.take_of_length_le, List.append_assoc] using h
  · rw [hvalue, he]
    change _ = Sphincs.tweakableHash _ _ _ (nativeNode root ++ (surrogateBytes (nativeNode pk) S).getD i.val [])
    rw [show nativeNode s = _ from hs]
    rfl
  · intro previous k hk
    rw [hu]
    by_cases h : k = i.val
    · rw [Aeneas.Std.Array.getElem!_Nat_set_eq array i k s ⟨h.symm, by simpa [h] using hi⟩, h]
      exact hs
    · rw [Aeneas.Std.Array.getElem!_Nat_set_ne array i k s (Ne.symm h)]
      exact previous k (by omega)

@[step] theorem surrogate_loop_spec (address : Address) (pk root : Node) (S : Sphincs.Bytes)
    (array : Surrogates) (hf : TreePrimitives.frame address pk 2 0) :
    lean_sphincs.tree.top_root_loop address root (stream (nativeNode pk) S 0) array 0#usize ⦃ out =>
      TreePrimitives.frame out.1 pk 2 0 ∧ nativeNode out.2.1 =
        surrogateFold (nativeNode pk) (surrogateBytes (nativeNode pk) S) (nativeNode root) 8 ∧
      validPrefix out.2.2 (nativeNode pk) S 8 ⦄ := by
  unfold lean_sphincs.tree.top_root_loop
  apply loop.spec_decr_nat
    (fun state : Address × Node × lean_sphincs.hash.SecretReader × Surrogates × Usize => 8-state.2.2.2.2.val)
    (fun (a,v,r,n,i) => i.val ≤ 8 ∧ TreePrimitives.frame a pk 2 0 ∧ r = stream (nativeNode pk) S i.val ∧
      nativeNode v = surrogateFold (nativeNode pk) (surrogateBytes (nativeNode pk) S) (nativeNode root) i.val ∧
      validPrefix n (nativeNode pk) S i.val)
  · rintro ⟨a,v,r,n,i⟩ ⟨hi,ha,hr,hv,hn⟩
    dsimp only at hi ha hr hv hn ⊢
    subst r
    by_cases hrun : i.val < 8
    · apply WP.spec_mono (take_step a pk v S n i hrun ha)
      intro out h
      cases out with
      | done _ => exact False.elim h
      | cont state =>
        rcases state with ⟨a',v',r',n',j⟩
        rcases h with ⟨hj,ha',hr',hv',hn'⟩
        dsimp only
        refine ⟨⟨by omega, ha', by simpa only [hj] using hr', ?_, by simpa only [hj] using hn' hn⟩, by omega⟩
        rw [hj, fold_next _ _ _ _ hrun, ← hv]
        exact hv'
    · have he : i.val = 8 := by omega
      have hlen : n.to_slice.len = 8#usize := by apply UScalar.eq_of_val_eq; simp
      have hstop : ¬i < 8#usize := by scalar_tac
      simp only [lean_sphincs.tree.top_root_loop.body,lift,bind_ok,hlen,ite_eq_right hstop,WP.spec_ok]
      exact ⟨ha, by simpa only [he] using hv, by simpa only [he] using hn⟩
  · exact ⟨by decide, hf, rfl, rfl, by intro j hj; exact False.elim (Nat.not_lt_zero j hj)⟩

@[step] theorem top_root_statement_spec (address : Address) (pk root : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (hf : address.val.take 27 = treePrefix pk 2 0) :
    lean_sphincs.tree.top_root address secret root ⦃ out =>
      nativeNode out.1.1 = surrogateFold (nativeNode pk) (surrogateBytes (nativeNode pk) (native secret).toList)
        (nativeNode root) 8 ∧
      (∀ j < 8, nativeNode (out.1.2[j]!) = (surrogateBytes (nativeNode pk) (native secret).toList).getD j []) ∧
      out.2.val.take 27 = treePrefix pk 2 0 ⦄ := by
  unfold lean_sphincs.tree.top_root
  step with WotsSource.domain_spec as ⟨domainAddress,hscoped⟩
  have head := domain_typed_head address pk 2 0 0 Sphincs.AddressType.surrogate hf
  have hhead : domainAddress.val.take 40 = typedKeyHead pk 2 0 0 Sphincs.AddressType.surrogate 0 0 := by rw [hscoped]; exact head
  step with hash_context_secrets_spec as ⟨reader,hreader⟩
  have hr : reader = stream (nativeNode pk) (native secret).toList 0 := by
    rw [hreader, hhead]
    simp only [stream, Implementation.Shake256.finalize, List.map_append, key_head_native, native_list, nativeNode]
  have ht : domainAddress.val.take 27 = treePrefix pk 2 0 := by
    have h := congrArg (List.take 27) hhead
    simpa only [List.take_take, show min 27 40 = 27 by decide, typed_prefix] using h
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, bind_ok, lean_sphincs.tree.HYPERTREE, hr]
  step with WotsSource.domain_spec as ⟨tree,htree⟩
  have tf : TreePrimitives.frame tree pk 2 0 := htree ▸ TreePrimitives.domain_tree_frame _ _ _ _ ht
  step with surrogate_loop_spec tree pk root (native secret).toList _ tf as ⟨finalAddress,finalRoot,array,ha,hroot,hs⟩
  exact ⟨hroot,hs,TreePrimitives.frame_prefix _ _ _ _ ha⟩

end RustCrypto.TopCache

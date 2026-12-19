module
public import RustCrypto.Fors.Signing.Core
public import LeanCrypto.OrderedPrefix
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
open RustCrypto.WotsChain RustCrypto.ForsPrimitives RustCrypto.TweakableBridge
open Sphincs (SigningKey Bytes)
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def rows (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) : Vector (Bytes × Bytes × List Bytes) Sphincs.forsTreeCount :=
  Vector.ofFn (reference key idx d)

def encodedPrefix (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :=
  LeanCrypto.OrderedPrefix.collect (rows key idx d) (fun row => encoded row)

def rootsPrefix (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :=
  LeanCrypto.OrderedPrefix.collect (rows key idx d) (fun row => row.1)

theorem opening_length (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) (t : Fin 16) :
    (encoded (reference key idx d t)).length = 198 := by
  let l := leafIndex d t
  have hp (z i : Nat) (v : Bytes) : (parentValue key idx t z i v).length = 18 := by
    simp only [parentValue,Sphincs.forsNode,Sphincs.tweakableHash,Sphincs.keccak,Functor.map,
      List.length_take,Sphincs.valueBytes,LeanVM.Protocol.KeccakHash.digestBytes,
      List.length_flatMap,LeanVM.Protocol.KeccakHash.wordBytes,List.length_map,List.length_range]
    simp
  have hv (z i : Nat) : (BuildRoot.merkleNode (leafValue key idx t) (parentValue key idx t) z i).length = 18 := by
    cases z with
    | zero => exact hp _ _ _
    | succ z => exact hp _ _ _
  have hs := Implementation.Shake256.read_secret LeanVM.Semantics.keccakF1600 key.publicSeed key.seed
    (secretAddress idx t) 1024 l
  have hsk : ((treeSecrets key idx t).getD l.val []).length = 18 := by
    rw [treeSecrets,←hs]
    exact Implementation.Shake256.read_length _ _ _
  unfold encoded reference
  rw [open_recursive]
  simp only [List.length_append,List.length_flatten,List.map_ofFn,Function.comp_def,hv]
  change ((treeSecrets key idx t).getD l.val []).length + _ = 198
  rw [hsk]
  decide

private theorem encoded_succ (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize)
    (i : Nat) (hi : i < 16) : encodedPrefix key idx d (i+1) = encodedPrefix key idx d i ++
      encoded (reference key idx d ⟨i,hi⟩) := by
  unfold encodedPrefix
  rw [LeanCrypto.OrderedPrefix.prefix_succ _ _ _ hi]
  exact congrArg (fun row : Bytes × Bytes × List Bytes => _ ++ encoded row)
    (Vector.getElem_ofFn (f := reference key idx d) (show i < Sphincs.forsTreeCount from hi))

private theorem roots_succ (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize)
    (i : Nat) (hi : i < 16) : rootsPrefix key idx d (i+1) = rootsPrefix key idx d i ++
      (reference key idx d ⟨i,hi⟩).1 := by
  unfold rootsPrefix
  rw [LeanCrypto.OrderedPrefix.prefix_succ _ _ _ hi]
  exact congrArg (fun row : Bytes × Bytes × List Bytes => _ ++ row.1)
    (Vector.getElem_ofFn (f := reference key idx d) (show i < Sphincs.forsTreeCount from hi))

private def invariant (key : SigningKey) (seed : Node) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize)
    (output : Slice U8) (roots : List U8) (state : Address × Slice U8 × List U8 × Usize) : Prop :=
  state.2.2.2.val ≤ 16 ∧ state.2.1.val.length = output.val.length ∧ frame state.1 seed idx ∧
  asBytes state.2.1.val = encodedPrefix key idx d state.2.2.2.val ++ (asBytes output.val).drop (198*state.2.2.2.val) ∧
  asBytes state.2.2.1 = asBytes roots ++ rootsPrefix key idx d state.2.2.2.val

theorem loop_spec (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (output : Slice U8) (roots : List U8) (hsize : 3168 ≤ output.val.length) (hframe : frame address seed idx)
    (hpk : nativeNode seed = key.publicSeed) (hsk : asBytes secret.val = key.seed) :
    lean_sphincs.fors.sign_loop address secret d
      (stepWord (Sphincs.position idx 0).2) output roots 0#usize ⦃ out =>
      frame out.1 seed idx ∧ asBytes out.2.1.val = encodedPrefix key idx d 16 ++ (asBytes output.val).drop 3168 ∧
      asBytes out.2.2 = asBytes roots ++ rootsPrefix key idx d 16 ⦄ := by
  unfold lean_sphincs.fors.sign_loop
  apply loop.spec_decr_nat (fun s : Address × Slice U8 × List U8 × Usize => 16 - s.2.2.2.val)
    (invariant key seed idx d output roots)
  · rintro ⟨current,currentOutput,currentRoots,i⟩ ⟨hcount,hlen,hcurrent,hbytes,hroots⟩
    dsimp only at hcount hlen hcurrent hbytes hroots ⊢
    by_cases hi : i.val < 16
    · apply WP.spec_mono (body_spec key idx d current seed secret currentOutput currentRoots i hi (by omega) hcurrent hpk hsk)
      intro result hresult
      cases result with
      | done x => exact False.elim hresult
      | cont s =>
        rcases s with ⟨next,buffer,rootBytes,j⟩
        rcases hresult with ⟨hj,hf,hb,hr⟩
        have hsizeRow := opening_length key idx d ⟨i.val,hi⟩
        have hl := congrArg List.length hb
        simp only [asBytes,List.length_map,List.length_append,List.length_take,List.length_drop,hsizeRow] at hl
        rw [Nat.min_eq_left (by omega)] at hl
        have hpre : (encodedPrefix key idx d i.val).length = 198*i.val := by
          have hb := congrArg List.length hbytes
          simp only [asBytes,List.length_map,List.length_append,List.length_drop] at hb
          omega
        have hend : 198*(i.val+1) = 198*i.val + (encoded (reference key idx d ⟨i.val,hi⟩)).length := by
          rw [hsizeRow]; omega
        have hfinal : asBytes buffer.val = encodedPrefix key idx d (i.val+1) ++ (asBytes output.val).drop (198*(i.val+1)) := by
          rw [hb,hend,hbytes,LeanCrypto.OrderedPrefix.replace_next _ _ _ _ hpre,← encoded_succ,← hend]
        have hroot : asBytes rootBytes = asBytes roots ++ rootsPrefix key idx d (i.val+1) := by
          rw [hr,hroots,List.append_assoc,← roots_succ]
        dsimp only [invariant]
        rw [hj]
        exact ⟨⟨by omega,by omega,hf,hfinal,hroot⟩,by omega⟩
    · have hstop : ¬i < lean_sphincs.params.FORS_TREES := by simp only [lean_sphincs.params.FORS_TREES]; scalar_tac
      have hi' : i.val = 16 := by omega
      simp only [lean_sphincs.fors.sign_loop.body, ite_eq_right hstop, WP.spec_ok]
      exact ⟨hcurrent,by simpa only [hi',Nat.reduceMul] using hbytes,by simpa only [hi'] using hroots⟩
  · change invariant key seed idx d output roots (address, output, roots, 0#usize)
    refine ⟨by scalar_tac, rfl, hframe, ?_, ?_⟩
    · change asBytes output.val = encodedPrefix key idx d 0 ++ (asBytes output.val).drop 0
      simp only [encodedPrefix,LeanCrypto.OrderedPrefix.prefix_zero,List.nil_append,List.drop_zero]
    · change asBytes roots = asBytes roots ++ rootsPrefix key idx d 0
      simp only [rootsPrefix,LeanCrypto.OrderedPrefix.prefix_zero,List.append_nil]

theorem encoded_full (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :
    encodedPrefix key idx d 16 = (List.ofFn (fun t => encoded (reference key idx d t))).flatten := by
  unfold encodedPrefix
  apply (LeanCrypto.OrderedPrefix.prefix_full (rows key idx d) (fun row => encoded row)).trans
  simp only [rows, Vector.toList_ofFn, List.flatMap_def, List.map_ofFn,Function.comp_def]
  rfl

theorem roots_full (key : SigningKey) (idx : Nat) (d : Aeneas.Std.Array U8 32#usize) :
    rootsPrefix key idx d 16 = (List.ofFn (fun t => (reference key idx d t).1)).flatten := by
  unfold rootsPrefix
  apply (LeanCrypto.OrderedPrefix.prefix_full (rows key idx d) (fun row => row.1)).trans
  simp only [rows, Vector.toList_ofFn, List.flatMap_def, List.map_ofFn, Function.comp_def]
  rfl

end RustCrypto.ForsSigning

module
public import RustCrypto.Fors.Signing.Core
public import RustCrypto.Common.OrderedPrefix
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsSigning
open RustCrypto.WotsChain RustCrypto.ForsPrimitives RustCrypto.TweakableBridge
open Sphincs.KeyGenerationAndSigning (ExpandedKey)
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

def rows (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) : Vector (Sphincs.Digest × Sphincs.ForsTreeOpening) Sphincs.forsTreeCount :=
  Vector.ofFn (reference key idx d)

def encodedPrefix (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :=
  OrderedPrefix.collect (rows key idx d) (fun row => row.2.toBytes)

def rootsPrefix (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :=
  OrderedPrefix.collect (rows key idx d) (fun row => HashSig.littleEndianBytes 18 row.1)

theorem opening_length (o : Sphincs.ForsTreeOpening) : o.toBytes.length = 198 := by
  have length (xs : List Sphincs.Digest) : (xs.flatMap (HashSig.littleEndianBytes 18)).length = xs.length*18 := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      change ((HashSig.littleEndianBytes 18 x) ++ xs.flatMap (HashSig.littleEndianBytes 18)).length = (xs.length+1)*18
      rw [List.length_append, ih]
      simp [HashSig.littleEndianBytes, Nat.add_mul, Nat.add_comm]
  rw [Sphincs.ForsTreeOpening.toBytes, Sphincs.digestsPayload, List.length_append, length, List.length_ofFn]
  simp [HashSig.littleEndianBytes, Sphincs.forsTreeHeight]

private theorem encoded_succ (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest)
    (i : Nat) (hi : i < 28) : encodedPrefix key idx d (i+1) = encodedPrefix key idx d i ++
      (reference key idx d ⟨i,hi⟩).2.toBytes := by
  unfold encodedPrefix
  rw [OrderedPrefix.prefix_succ _ _ _ hi]
  exact congrArg (fun row : Sphincs.Digest × Sphincs.ForsTreeOpening => _ ++ row.2.toBytes)
    (Vector.getElem_ofFn (f := reference key idx d) (show i < Sphincs.forsTreeCount from hi))

private theorem roots_succ (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest)
    (i : Nat) (hi : i < 28) : rootsPrefix key idx d (i+1) = rootsPrefix key idx d i ++
      HashSig.littleEndianBytes 18 (reference key idx d ⟨i,hi⟩).1 := by
  unfold rootsPrefix
  rw [OrderedPrefix.prefix_succ _ _ _ hi]
  exact congrArg (fun row : Sphincs.Digest × Sphincs.ForsTreeOpening => _ ++ HashSig.littleEndianBytes 18 row.1)
    (Vector.getElem_ofFn (f := reference key idx d) (show i < Sphincs.forsTreeCount from hi))

private def invariant (key : ExpandedKey) (seed : Node) (idx : Sphincs.Index) (d : Sphincs.MessageDigest)
    (output : Slice U8) (roots : List U8) (state : Address × Slice U8 × List U8 × Usize) : Prop :=
  state.2.2.2.val ≤ 28 ∧ state.2.1.val.length = output.val.length ∧ frame state.1 seed idx ∧
  asBytes state.2.1.val = encodedPrefix key idx d state.2.2.2.val ++ (asBytes output.val).drop (198*state.2.2.2.val) ∧
  asBytes state.2.2.1 = asBytes roots ++ rootsPrefix key idx d state.2.2.2.val

theorem loop_spec (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (output : Slice U8) (roots : List U8) (hsize : 5544 ≤ output.val.length) (hframe : frame address seed idx)
    (hpk : nativeNode seed = key.publicSeed) (hsk : asBytes secret.val = key.secretSeed.bytes.toList) :
    lean_sphincs.fors.sign_loop address secret (ForsDigest.digestBytes d)
      (stepWord (Sphincs.leafOfIndex 0 idx).val) output roots 0#usize ⦃ out =>
      frame out.1 seed idx ∧ asBytes out.2.1.val = encodedPrefix key idx d 28 ++ (asBytes output.val).drop 5544 ∧
      asBytes out.2.2 = asBytes roots ++ rootsPrefix key idx d 28 ⦄ := by
  unfold lean_sphincs.fors.sign_loop
  apply loop.spec_decr_nat (fun s : Address × Slice U8 × List U8 × Usize => 28 - s.2.2.2.val)
    (invariant key seed idx d output roots)
  · rintro ⟨current,currentOutput,currentRoots,i⟩ ⟨hcount,hlen,hcurrent,hbytes,hroots⟩
    dsimp only at hcount hlen hcurrent hbytes hroots ⊢
    by_cases hi : i.val < 28
    · apply WP.spec_mono (body_spec key idx d current seed secret currentOutput currentRoots i hi (by omega) hcurrent hpk hsk)
      intro result hresult
      cases result with
      | done x => exact False.elim hresult
      | cont s =>
        rcases s with ⟨next,buffer,rootBytes,j⟩
        rcases hresult with ⟨hj,hf,hb,hr⟩
        have hsizeRow := opening_length (reference key idx d ⟨i.val,hi⟩).2
        have hl := congrArg List.length hb
        simp only [asBytes,List.length_map,List.length_append,List.length_take,List.length_drop,hsizeRow] at hl
        rw [Nat.min_eq_left (by omega)] at hl
        have hpre : (encodedPrefix key idx d i.val).length = 198*i.val := by
          rw [Nat.mul_comm]
          exact OrderedPrefix.prefix_length (rows key idx d) (fun row => row.2.toBytes) 198 (fun row => opening_length row.2) i.val hcount
        have hend : 198*(i.val+1) = 198*i.val + (reference key idx d ⟨i.val,hi⟩).2.toBytes.length := by
          rw [hsizeRow]; omega
        have hfinal : asBytes buffer.val = encodedPrefix key idx d (i.val+1) ++ (asBytes output.val).drop (198*(i.val+1)) := by
          rw [hb,hend,hbytes,OrderedPrefix.replace_next _ _ _ _ hpre,← encoded_succ,← hend]
        have hroot : asBytes rootBytes = asBytes roots ++ rootsPrefix key idx d (i.val+1) := by
          rw [hr,hroots,List.append_assoc,← roots_succ]
        dsimp only [invariant]
        rw [hj]
        exact ⟨⟨by omega,by omega,hf,hfinal,hroot⟩,by omega⟩
    · have hstop : ¬i < lean_sphincs.params.FORS_TREES := by simp only [lean_sphincs.params.FORS_TREES]; scalar_tac
      have hi' : i.val = 28 := by omega
      simp only [lean_sphincs.fors.sign_loop.body, ite_eq_right hstop, WP.spec_ok]
      exact ⟨hcurrent,by simpa only [hi',Nat.reduceMul] using hbytes,by simpa only [hi'] using hroots⟩
  · change invariant key seed idx d output roots (address, output, roots, 0#usize)
    refine ⟨by scalar_tac, rfl, hframe, ?_, ?_⟩
    · change asBytes output.val = encodedPrefix key idx d 0 ++ (asBytes output.val).drop 0
      simp only [encodedPrefix,OrderedPrefix.prefix_zero,List.nil_append,List.drop_zero]
    · change asBytes roots = asBytes roots ++ rootsPrefix key idx d 0
      simp only [rootsPrefix,OrderedPrefix.prefix_zero,List.append_nil]

theorem encoded_full (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :
    encodedPrefix key idx d 28 = (List.ofFn (fun t => (reference key idx d t).2.toBytes)).flatten := by
  unfold encodedPrefix
  apply (OrderedPrefix.prefix_full (rows key idx d) (fun row => row.2.toBytes)).trans
  simp only [rows, Vector.toList_ofFn, List.flatMap_def, List.map_ofFn,Function.comp_def]

theorem roots_full (key : ExpandedKey) (idx : Sphincs.Index) (d : Sphincs.MessageDigest) :
    rootsPrefix key idx d 28 = Sphincs.digestsPayload (fun t => (reference key idx d t).1) := by
  unfold rootsPrefix Sphincs.digestsPayload
  apply (OrderedPrefix.prefix_full (rows key idx d) (fun row => HashSig.littleEndianBytes 18 row.1)).trans
  simp only [rows, Vector.toList_ofFn, List.flatMap_def, List.map_ofFn, Function.comp_def]

end RustCrypto.ForsSigning

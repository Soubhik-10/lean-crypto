module
public import RustCrypto.Hash.Secrets
public import RustCrypto.Tree.Build.Finish
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto

/-- Each FORS leaf consumes exactly the next 18 bytes and returns the selected raw secret
together with the advanced reader inside TreeKind. -/
@[step] theorem tree_leaf_fors_stream (address : lean_sphincs.hash.HashContext)
    (seed : Aeneas.Std.Array U8 32#usize) (tree pair index : U32) (reader : lean_sphincs.hash.SecretReader) :
    lean_sphincs.tree.tree_leaf address seed (.Fors tree pair reader) index ⦃ out =>
      let (bytes, next) := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 reader 18
      out.1.2.val = bytes.map (fun b => (⟨b.toBitVec⟩ : U8)) ∧ out.2.2 = .Fors tree pair next ⦄ := by
  unfold lean_sphincs.tree.tree_leaf
  simp only [alloy_primitives.bits.fixed.FixedBytes.new, lean_sphincs.params.FORS_HEIGHT]
  step*

namespace ForsStream
abbrev Node := Aeneas.Std.Array U8 18#usize
abbrev Address := lean_sphincs.hash.HashContext
open lean_sphincs.tree (TreeKind)
open Implementation.Shake256 (Reader)

open BuildRoot (finish finish_spec)

private theorem parent_total (address : Address) (tree pair : U32) (reader : Reader)
    (height index : U32) (left right : Node) (hheight : height.val ≤ 10) :
    lean_sphincs.tree.tree_parent address (.Fors tree pair reader) height index left right ⦃ _ => True ⦄ := by
  unfold lean_sphincs.tree.tree_parent
  simp only [lean_sphincs.params.FORS_HEIGHT, Aeneas.Std.bind_assoc]
  step*

/-- A subtree consumes its leaves from left to right. The right subtree starts after
the entire left subtree, even when the authentication path slice is empty. -/
private theorem subtree_stream (n : Nat) (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (tree pair : U32) (reader : Reader) (height index target : U32) (path : Slice Node)
    (hvalue : height.val = n) (hh : n ≤ 10) (hi : index.val < 2^(10-n)) :
    lean_sphincs.tree.build_subtree address seed (.Fors tree pair reader) (height, index) target path
      ⦃ out => out.2.2.1 = .Fors tree pair {reader with offset := reader.offset + 18 * 2^n} ∧
        ∀ base, reader.offset = base + 18 * (index.val * 2^n) → target.val / 2^n = index.val →
          out.1.2.val = (Implementation.Shake256.read LeanVM.Semantics.keccakF1600
            {reader with offset := base + 18 * target.val} 18).1.map (fun b => (⟨b.toBitVec⟩ : U8)) ⦄ := by
  induction n generalizing address reader height index path with
  | zero =>
    have hz : height = 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_left hz, Aeneas.Std.bind_assoc]
    step with tree_leaf_fors_stream address seed tree pair index reader as ⟨leafResult, hleaf⟩
    rcases leafResult with ⟨⟨leaf, secret⟩, next, kind⟩
    have choose : (if index = target then ok secret else alloy_primitives.bits.fixed.FixedBytes.ZERO 18#usize)
        ⦃ selected => index = target → selected = secret ⦄ := by
      split <;> simp_all [alloy_primitives.bits.fixed.FixedBytes.ZERO, WP.spec_ok]
    step with choose as ⟨selected, hselected⟩
    change finish next kind path height index target leaf selected ⦃ _ ⦄
    apply WP.spec_mono (finish_spec next kind path height index target leaf selected (by scalar_tac))
    intro out hout
    constructor
    · simpa only [hout.2.2, Nat.pow_zero, Nat.mul_one, Implementation.Shake256.read] using hleaf.2
    · intro base hoff htarget
      have he : index = target := UScalar.eq_of_val_eq (by simpa using htarget.symm)
      have hr : {reader with offset := base + 18 * target.val} = reader := by
        cases reader
        simp_all
      rw [hout.1, hselected he, hr]
      exact hleaf.1
  | succ n ih =>
    have hn : height ≠ 0#u32 := by scalar_tac
    unfold lean_sphincs.tree.build_subtree
    simp only [Aeneas.Std.uncurry, ite_eq_right hn, Aeneas.Std.bind_assoc]
    have hp : 2^(10-n) = 2*2^(10-(n+1)) := by
      have h : 10-n = (10-(n+1))+1 := by omega
      rw [h, Nat.pow_succ]
      omega
    have bound : 2^(10-(n+1)) ≤ 1024 :=
      calc _ ≤ 2^10 := Nat.pow_le_pow_right (by decide) (Nat.sub_le _ _)
           _ = 1024 := by decide
    have hib : index.val < 1024 := by omega
    step as ⟨child, hchild⟩
    step as ⟨idx, hidx⟩
    step with ih address reader child idx path (by scalar_tac) (by omega) (by rw [hidx, hp]; omega)
      as ⟨leftResult, hleft, hls⟩
    rcases leftResult with ⟨⟨left, leftSecret⟩, afterLeft, leftKind, leftPath⟩
    dsimp only at hleft hls
    simp only [hleft]
    step as ⟨rightIdx, hrightIdx⟩
    step with ih afterLeft _ child rightIdx leftPath (by scalar_tac) (by omega) (by rw [hrightIdx, hidx, hp]; omega)
      as ⟨rightResult, hright, hrs⟩
    rcases rightResult with ⟨⟨right, rightSecret⟩, afterRight, rightKind, rightPath⟩
    dsimp only at hright hrs
    simp only [hright]
    step with parent_total afterRight tree pair _ height index left right (by omega)
      as ⟨parentResult⟩
    rcases parentResult with ⟨node, finalAddress⟩
    step as ⟨shifted, hshift⟩
    step as ⟨parity, hparity⟩
    have hpv : parity.val = target.val / 2^n % 2 := by
      have hc : child.val = n := by scalar_tac
      rw [hparity, UScalar.val_and, show (1#u32).val = 1 from rfl, Nat.and_one_is_mod,
        hshift, hc, Nat.shiftRight_eq_div_pow]
    have choose : (if parity = 0#u32 then ok leftSecret else ok rightSecret)
        ⦃ selected => selected = if parity = 0#u32 then leftSecret else rightSecret ⦄ := by
      split <;> simp [*, WP.spec_ok]
    step with choose as ⟨selected, hselected⟩
    apply WP.spec_mono (finish_spec finalAddress _ rightPath height index target node selected (by omega))
    intro out hout
    constructor
    · rw [hout.2.2]
      congr 2
      simp [Nat.pow_succ]
      omega
    · intro base hoff ht
      rw [hout.1, hselected]
      rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul] at ht
      have hbase : reader.offset = base + 18 * (idx.val * 2^n) := by
        rw [hidx]
        simpa only [Nat.pow_succ, Nat.mul_assoc, Nat.mul_left_comm, Nat.mul_comm] using hoff
      by_cases hbit : parity = 0#u32
      · rw [ite_eq_left hbit]
        apply hls base hbase
        rw [hidx]
        have h := congrArg UScalar.val hbit
        have hz : (0#u32).val = 0 := rfl
        omega
      · rw [ite_eq_right hbit]
        apply hrs base
        · rw [hrightIdx, Nat.add_mul, Nat.one_mul, Nat.mul_add, hbase]
          omega
        · have hb : parity.val ≠ 0 := fun he => hbit (UScalar.eq_of_val_eq he)
          rw [hrightIdx, hidx]
          omega

/-- The compiled traversal advances by exactly one 18-byte block per leaf. -/
theorem subtree_cursor (n : Nat) (address : Address) (seed : Aeneas.Std.Array U8 32#usize)
    (tree pair : U32) (reader : Reader) (height index target : U32) (path : Slice Node)
    (hvalue : height.val = n) (hh : n ≤ 10) (hi : index.val < 2^(10-n)) :
    lean_sphincs.tree.build_subtree address seed (.Fors tree pair reader) (height, index) target path
      ⦃ out => out.2.2.1 = .Fors tree pair {reader with offset := reader.offset + 18 * 2^n} ⦄ :=
  WP.spec_mono (subtree_stream n address seed tree pair reader height index target path hvalue hh hi)
    (fun _ hout => hout.1)

/-- For the upstream FORS stream, the secret returned by the extracted 1024-leaf
tree is exactly the upstream digest at the selected leaf. -/
theorem build_tree_secret (key : Sphincs.KeyGenerationAndSigning.ExpandedKey) (idx : Sphincs.Index)
    (t : Sphincs.ForsTreeIndex) (selected : Sphincs.ForsLeafIndex) (address : Address)
    (seed : Aeneas.Std.Array U8 32#usize) (tree pair target : U32) (path : Slice Node)
    (ht : target.val = selected.val) :
    let input := Sphincs.addressedHashInput key.publicSeed (Sphincs.keygenDomainFields (.forsTree idx t))
      key.secretSeed.bytes.toList
    lean_sphincs.tree.build_tree address seed (.Fors tree pair ⟨input, 0⟩) 10#u32 target path ⦃ out =>
      HashSig.ofLittleEndianBytes 18 (out.1.2.val.map fun b => UInt8.ofBitVec b.bv) =
        (Sphincs.KeyGenerationAndSigning.forsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key idx t) selected ⦄ := by
  dsimp only
  unfold lean_sphincs.tree.build_tree
  step with subtree_stream 10 address seed tree pair _ 10#u32 0#u32 target path rfl (by decide) (by decide)
    as ⟨out, next, kind, rest, hkind, hsecret⟩
  have hb : target.val < 2^10 := by simpa only [ht, Sphincs.forsTreeHeight] using selected.isLt
  have hout := hsecret 0 (by decide) (Nat.div_eq_of_lt hb)
  rw [hout, ht]
  simpa only [Nat.zero_add, List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec, List.map_id_fun',
    id_eq, Sphincs.KeyGenerationAndSigning.forsSecrets, Sphincs.addressedHashInput,
    Implementation.Shake256.finalize, Implementation.Shake256.update, List.nil_append]
    using Implementation.Shake256.read_secret LeanVM.Semantics.keccakF1600 key (.forsTree idx t) _ selected

end ForsStream

end RustCrypto

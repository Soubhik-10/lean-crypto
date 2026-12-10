module
public import RustCrypto.Fors.Digest
public import RustCrypto.Fors.Window
public import Statement.LeanSphincs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsDigest

def digestBytes (digest : Sphincs.MessageDigest) : Aeneas.Std.Array U8 39#usize :=
  Aeneas.Std.Array.from ((HashSig.littleEndianBytes 39 digest).map fun b => (⟨b.toBitVec⟩ : U8))
    (by simp [HashSig.littleEndianBytes])

theorem digest_byte (d : Sphincs.MessageDigest) (i : Nat) (hi : i < 39) :
    ((digestBytes d).val[i]!).val = Sphincs.messageDigestByte d i := by
  rw [getElem!_pos _ i (by simpa using hi)]
  simp only [digestBytes, Aeneas.Std.Array.from_val, List.getElem_map, HashSig.littleEndianBytes,
    List.getElem_ofFn, UInt8.toBitVec_ofBitVec]
  rfl

private theorem bit_window (d : Sphincs.MessageDigest) (p j : Nat)
    (hp : p+2 < 39) (hj : j < 24) :
    Sphincs.messageDigestBit d (8*p+j) =
      windowBit ((digestBytes d).val[p]!).val ((digestBytes d).val[p+1]!).val
        ((digestBytes d).val[p+2]!).val j := by
  rw [digest_byte _ _ (by omega), digest_byte _ _ (by omega), digest_byte _ _ hp]
  unfold Sphincs.messageDigestBit windowBit
  split_ifs with h₀ h₁
  · rw [show (8*p+j)/8 = p by omega, show (8*p+j)%8 = j by omega]
  · rw [show (8*p+j)/8 = p+1 by omega, show 7-(8*p+j)%8 = 15-j by omega]
  · rw [show (8*p+j)/8 = p+2 by omega, show 7-(8*p+j)%8 = 23-j by omega]

private theorem fold_values_agree (values : List Nat) (f g : Nat → Nat → Nat)
    (h : ∀ j ∈ values, ∀ value, f value j = g value j) (initial : Nat) :
    values.foldl f initial = values.foldl g initial := by
  induction values generalizing initial with
  | nil => rfl
  | cons j rest ih =>
    simp only [List.foldl_cons]
    rw [h j (by simp)]
    exact ih (fun j hj value => h j (by simp [hj]) value) (g initial j)

theorem selected_eq (d : Sphincs.MessageDigest) (k : Sphincs.ForsTreeIndex) :
    selected (digestBytes d) k.val = (Sphincs.digestForsLeaves d k).val := by
  let p := k.val*10/8
  let offset := k.val*10%8
  have hk : k.val < 28 := k.isLt
  have hp : p+2 < 39 := by dsimp [p]; omega
  have ho : offset < 8 := Nat.mod_lt _ (by decide)
  have hpos : 10*k.val = 8*p+offset := by dsimp [p,offset]; omega
  have hfield : (List.range 10).foldl (fun n j => 2*n+Sphincs.messageDigestBit d (10*k.val+j)) 0 =
      windowField ((digestBytes d).val[p]!).val ((digestBytes d).val[p+1]!).val
        ((digestBytes d).val[p+2]!).val offset := by
    unfold windowField
    apply fold_values_agree
    intro j hj n
    have hj' : j < 10 := List.mem_range.mp hj
    rw [hpos, Nat.add_assoc, bit_window d p (offset+j) hp (by omega)]
  change _ = ((List.range 10).foldl (fun n j => 2*n+Sphincs.messageDigestBit d (10*k.val+j)) 0) % 1024
  rw [hfield, window_field_eq _ _ _ _ (by scalar_tac) (by scalar_tac) (by scalar_tac) ho]
  simp [selected, p, offset, Nat.shiftRight_eq_div_pow]

/-- The source selects exactly the release's ten-bit FORS leaf in each of the 28 trees. -/
@[step] theorem leaf_position_statement_spec (d : Sphincs.MessageDigest) (i : Usize)
    (hi : i.val < 28) :
    lean_sphincs.fors.leaf_position (digestBytes d) i
      ⦃ out => out.val = i.val * 1024 + (Sphincs.digestForsLeaves d ⟨i.val,hi⟩).val ⦄ := by
  apply WP.spec_mono (leaf_position_spec _ _ hi)
  intro out hout
  rw [hout, selected_eq d ⟨i.val,hi⟩]

end RustCrypto.ForsDigest

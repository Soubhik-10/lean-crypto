module
public import RustCrypto.Fors.Digest
public import RustCrypto.Common.BigEndian
public import RustCrypto.Hash.AddressBridge
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsDigest
open RustCrypto.AddressBridge RustCrypto.BigEndian

private theorem field_at (xs : Sphincs.Bytes) (hlen : xs.length = 20) (k : Nat) (hk : k < 16) :
    Sphincs.toNat xs / 2^(160-10*(k+1)) % 1024 =
      (256 * (xs[k*10/8]'(by omega)).toNat + (xs[k*10/8+1]'(by omega)).toNat) /
        2^(6-k*10%8) % 1024 := by
  let p := k*10/8
  let tail := xs.drop (p+2)
  have hp : p+1 < xs.length := by dsimp [p]; omega
  have hadd : (xs.take p ++ [xs[p],xs[p+1]]) ++ tail = xs := by
    rw [show xs.take p ++ [xs[p],xs[p+1]] = xs.take (p+2) by
      change _ = xs.take ((p+1)+1)
      rw [List.take_succ_eq_append_getElem hp, List.take_succ_eq_append_getElem (by omega : p < xs.length)]
      rw [List.append_assoc]
      rfl]
    exact List.take_append_drop _ _
  have hvalue := congrArg Sphincs.toNat hadd
  unfold Sphincs.toNat at hvalue
  simp only [List.foldl_append,List.foldl_cons,List.foldl_nil] at hvalue
  rw [fold_bytes] at hvalue
  have he : 160-10*(k+1) = 8*tail.length+(6-k*10%8) := by
    simp only [tail,List.length_drop,hlen,p]
    omega
  rw [he,Nat.pow_add,←Nat.div_div_eq_div_mul,Nat.pow_mul]
  change (Sphincs.toNat xs / 256^tail.length) / _ % 1024 = _
  have hv : Sphincs.toNat xs / 256^tail.length =
      256*(256*Sphincs.toNat (xs.take p) + xs[p].toNat) + xs[p+1].toNat := by
    change _ = Sphincs.toNat xs at hvalue
    rw [←hvalue,Nat.mul_add_div (show 0 < 256^tail.length from Nat.pow_pos (by decide : 0 < 256)),
      Nat.div_eq_of_lt (toNat_lt tail),Nat.add_zero]
    rfl
  rw [hv]
  change _ = (256*xs[p].toNat+xs[p+1].toNat)/_ % 1024
  have ho : k*10%8=0 ∨ k*10%8=2 ∨ k*10%8=4 ∨ k*10%8=6 := by omega
  rcases ho with h|h|h|h <;> rw [h] <;> norm_num <;> omega

theorem selected_eq (d : Aeneas.Std.Array U8 32#usize) (k : Nat) (hk : k < 16) :
    selected d k = ((Implementation.digestFields (native d).toList).2)[k]! := by
  let xs := (native d).toList
  have hlen : xs.length = 32 := by simp [xs]
  have h20 : (xs.take 20).length = 20 := by simp [hlen]
  have hi : k < Sphincs.forsTreeCount := hk
  simp only [Implementation.digestFields]
  rw [getElem!_pos _ k (by simpa using hi)]
  simp only [List.getElem_map,List.getElem_range,Sphincs.forsTreeHeight]
  rw [field_at (xs.take 20) h20 k hk]
  have hb (i : Nat) (hi : i < 20) : ((xs.take 20)[i]'(by omega)).toNat = d.val[i]!.val := by
    have hd : i < d.val.length := by have := d.property; change d.val.length = 32 at this; omega
    rw [getElem!_pos d.val i hd]
    simp only [xs, List.getElem_take, native_list, List.getElem_map, UInt8.toNat_ofBitVec]
    rfl
  rw [hb _ (by omega), hb _ (by omega)]
  unfold selected
  simp only [Nat.shiftRight_eq_div_pow]
  have hc : (d.val[k*10/8+2]!).val < 256 := (d.val[k*10/8+2]!).bv.isLt
  have ho : k*10%8=0 ∨ k*10%8=2 ∨ k*10%8=4 ∨ k*10%8=6 := by omega
  rcases ho with h|h|h|h <;> rw [h] <;> norm_num at hc ⊢ <;> omega

@[step] theorem leaf_position_statement_spec (d : Aeneas.Std.Array U8 32#usize) (i : Usize)
    (hi : i.val < 16) :
    lean_sphincs.fors.leaf_position d i ⦃ out =>
      out.val = i.val*1024+((Implementation.digestFields (native d).toList).2)[i.val]! ⦄ := by
  apply WP.spec_mono (leaf_position_spec _ _ hi)
  intro out hout
  rw [hout, selected_eq d i.val hi]

end RustCrypto.ForsDigest

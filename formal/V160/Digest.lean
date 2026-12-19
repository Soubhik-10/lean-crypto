module
public import V160.Encoding
@[expose] public section
namespace V160
open leanSphincs HashSig Sphincs

/-- The leading digits are unchanged when the unused suffix is discarded. -/
private theorem shift_suffix (xs ys : Bytes) :
    ofBigEndian (xs ++ ys) / 2^(8 * ys.length) = ofBigEndian xs := by
  induction ys using List.reverseRecOn with
  | nil => simp
  | append_singleton ys b ih =>
    have last (zs : Bytes) : ofBigEndian (zs ++ [b]) = 256 * ofBigEndian zs + b.toNat := by
      simp [ofBigEndian, List.foldl_append]
    rw [← List.append_assoc, last, List.length_append, List.length_singleton,
      Nat.mul_succ, Nat.add_comm (8 * ys.length) 8, Nat.pow_add, ← Nat.div_div_eq_div_mul]
    change (256 * ofBigEndian (xs ++ ys) + b.toNat) / 256 / _ = _
    rw [Nat.mul_add_div (by decide : 0 < 256), Nat.div_eq_of_lt b.toNat_lt, Nat.add_zero, ih]

theorem fors_indices (d : Bytes) (hd : d.length = 32) :
    ((List.range Spec.K).map fun c =>
      Spec.toNat (d.take 22) / 2^(176 - Spec.A*(c+1)) % 2^Spec.A) =
      base2b d forsTreeHeight forsTreeCount := by
  have pre := shift_suffix (d.take 22) (d.drop 22)
  rw [List.take_append_drop, List.length_drop, hd] at pre
  unfold base2b
  apply List.map_congr_left
  intro i hi
  have hi' : i < 17 := List.mem_range.mp hi
  change ofBigEndian (d.take 22) / 2^(176-10*(i+1)) % 1024 =
    ofBigEndian d / 2^(8*d.length-10*(i+1)) % 1024
  rw [← pre, Nat.div_div_eq_div_mul, ← Nat.pow_add, hd,
    show 8*(32-22)+(176-10*(i+1)) = 8*32-10*(i+1) by omega]

theorem digest_eq (r p root : Bytes) (m : Message) :
    run (Spec.digest r p root m.bytes.toList) = messageDigest r p root m := by
  simp only [Spec.digest, run_bind, run_hash, run_pure, messageDigest, messageDigestInput,
    frame_eq, fors_indices _ (keccak_length _)]
  rfl

theorem digits_eq (p : Bytes) (l t k : Nat) (m c : Bytes) :
    run (Spec.digits p l t k m c) = digits p l t k m c := by
  simp only [Spec.digits, run_bind, run_map, run_pure, run_hash, digits, base2b, keccak_length]
  rfl

end V160

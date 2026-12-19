module
public import LeanCrypto.Bytes
@[expose] public section
namespace LeanCrypto.BigEndian

def encode (width x : Nat) : Bytes :=
  (List.range width).reverse.map fun i => (x / 256 ^ i).toUInt8

def decode (xs : Bytes) : Nat := xs.foldl (fun n b => 256 * n + b.toNat) 0

theorem fold_bytes (bytes : Bytes) (acc : Nat) :
    bytes.foldl (fun a (b : UInt8) => 256 * a + b.toNat) acc =
      256 ^ bytes.length * acc + decode bytes := by
  induction bytes generalizing acc with
  | nil => simp [decode]
  | cons b rest ih =>
    simp only [decode,List.foldl_cons,List.length_cons,Nat.pow_succ]
    rw [ih,ih (256*0+b.toNat)]
    simp [Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]

private theorem toNat_cons (b : UInt8) (xs : Bytes) :
    decode (b::xs) = 256^xs.length * b.toNat + decode xs := by
  unfold decode
  simp only [List.foldl_cons,Nat.mul_zero,Nat.zero_add]
  exact fold_bytes xs b.toNat

theorem toNat_lt (xs : Bytes) : decode xs < 256^xs.length := by
  induction xs with
  | nil => decide
  | cons b xs ih =>
    rw [toNat_cons,List.length_cons,Nat.pow_succ]
    have hb : b.toNat + 1 ≤ 256 := b.toNat_lt
    calc
      _ < 256^xs.length * (b.toNat+1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hb

theorem bigEndian_succ (n x : Nat) :
    encode (n+1) x = encode n (x / 256) ++ [x.toUInt8] := by
  simp only [encode,List.range_succ_eq_map,List.reverse_cons,List.map_append,
    List.map_cons,List.map_nil,← List.map_reverse,List.map_map,Nat.pow_zero,Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp,Nat.div_div_eq_div_mul,Nat.pow_succ']

theorem bigEndian_toNat (xs : Bytes) :
    encode xs.length (decode xs) = xs := by
  suffices ∀ ys : List UInt8, encode ys.reverse.length (decode ys.reverse) = ys.reverse by
    simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => rfl
  | cons b rest ih =>
    rw [List.reverse_cons]
    let xs := rest.reverse
    have h : decode (xs ++ [b]) = 256 * decode xs + b.toNat := by
      simp [decode,List.foldl_append]
    have hb := b.toNat_lt
    rw [List.length_append,List.length_singleton,h,bigEndian_succ]
    have hdiv : (256 * decode xs + b.toNat) / 256 = decode xs := by omega
    rw [hdiv,ih]
    congr 2
    apply UInt8.toNat_inj.mp
    simp

theorem toNat_bigEndian (n x : Nat) (hx : x < 256^n) :
    decode (encode n x) = x := by
  induction n generalizing x with
  | zero =>
    have : x = 0 := by simpa using hx
    subst x
    rfl
  | succ n ih =>
    rw [bigEndian_succ]
    have h : x / 256 < 256^n := by
      apply (Nat.div_lt_iff_lt_mul (by decide : 0 < 256)).2
      simpa [Nat.pow_succ] using hx
    have he : ∀ bs : Bytes, decode (bs ++ [x.toUInt8]) = 256 * decode bs + x%256 := by
      intro bs; simp [decode,List.foldl_append]
    rw [he,ih _ h]
    omega

end LeanCrypto.BigEndian

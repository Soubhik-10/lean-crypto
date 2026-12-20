module

public import LeanCrypto.Bytes

@[expose] public section
namespace Dsa.Native.MlWire

open LeanCrypto

/-- Interpret fixed-width digits with the first digit in the least-significant bits. -/
def value (width : Nat) : List Nat → Nat
  | [] => 0
  | x :: xs => x + 2 ^ width * value width xs

/-- Read successive low digits, as with a mask and right shift. -/
def digits (width : Nat) : Nat → Nat → List Nat
  | 0, _ => []
  | n + 1, x => x % (2 ^ width) :: digits width n (x / (2 ^ width))

theorem digits_length (w n x : Nat) : (digits w n x).length = n := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => simp [digits, ih]

theorem digits_value (w : Nat) (xs : List Nat) (fit : ∀ x ∈ xs, x < 2 ^ w) :
    digits w xs.length (value w xs) = xs := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    have hx := fit x (by simp)
    have hxs : ∀ v ∈ xs, v < 2 ^ w := fun v hv => fit v (by simp [hv])
    simp [value, digits, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w),
      Nat.mod_eq_of_lt hx, Nat.div_eq_of_lt hx, ih hxs]

private theorem radix_split (x a b : Nat) (ha : 0 < a) (hb : 0 < b) :
    x % (a * b) = x % a + a * ((x / a) % b) := by
  have bound (y : Nat) (hy : y < b) : x % a + a * y < a * b := by
    calc
      x % a + a * y < a + a * y := Nat.add_lt_add_right (Nat.mod_lt x ha) _
      _ = a * (y + 1) := by rw [Nat.mul_succ, Nat.add_comm]
      _ ≤ a * b := Nat.mul_le_mul_left _ hy
  calc
    x % (a * b) = (x % a + a * (x / a)) % (a * b) :=
      congrArg (· % (a * b)) (Nat.mod_add_div x a).symm
    _ = x % a + a * ((x / a) % b) := by
      rw [Nat.add_mod, Nat.mul_mod_mul_left]
      have hx : x % a < a * b := by simpa using bound 0 hb
      rw [Nat.mod_eq_of_lt hx, Nat.mod_eq_of_lt (bound _ (Nat.mod_lt _ hb))]

theorem value_digits (w n x : Nat) : value w (digits w n x) = x % 2 ^ (w * n) := by
  induction n generalizing x with
  | zero => simp [digits, value, Nat.mod_one]
  | succ n ih =>
    rw [digits, value, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_comm (2 ^ (w * n)) (2 ^ w)]
    exact (radix_split x _ _ (Nat.two_pow_pos _) (Nat.two_pow_pos _)).symm

private theorem value_append (w : Nat) (xs ys : List Nat) :
    value w (xs ++ ys) = value w xs + 2 ^ (w * xs.length) * value w ys := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    simp [value, ih, Nat.mul_succ, Nat.pow_add, Nat.mul_add, Nat.mul_assoc,
      Nat.add_assoc, Nat.mul_comm (2 ^ (w * xs.length)) (2 ^ w)]

/-- Translate the refill/append operation in the 32-bit Rust buffer. The low
bits already in the buffer cannot overlap the incoming digit. -/
theorem append_bits (w p x buffer : Nat) (fit : x < 2 ^ w)
    (bound : buffer < 2 ^ p) (width : p + w ≤ 32) :
    (buffer ||| x <<< p) = buffer + 2 ^ p * x ∧ (buffer ||| x <<< p) < 2 ^ 32 := by
  have eq : (buffer ||| x <<< p) = 2 ^ p * x + buffer := by
    rw [Nat.or_comm, ← Nat.shiftLeft_add_eq_or_of_lt bound, Nat.shiftLeft_eq, Nat.mul_comm]
  have lim := Nat.mul_lt_mul_of_pos_left fit (Nat.two_pow_pos p)
  rw [eq, Nat.add_comm]
  refine ⟨rfl, Nat.lt_of_lt_of_le ?_ (Nat.pow_le_pow_right (by decide) width)⟩
  rw [Nat.pow_add]
  exact Nat.lt_of_lt_of_le (Nat.add_lt_add_right bound _)
    (by rw [Nat.add_comm]; exact Nat.mul_le_mul_left _ fit)

/-- One Rust packing iteration emits all available bytes and retains the low
fewer than eight pending bits of the stream after their removal. -/
def packLoop (w : Nat) : Nat → Nat → List Nat → List Nat × Nat
  | _, buf, [] => ([], buf)
  | p, buf, x :: xs =>
    let merged := buf + 2 ^ p * x
    let emitted := (p + w) / 8
    let tail := packLoop w ((p + w) % 8) (merged / 2 ^ (8 * emitted)) xs
    (digits 8 emitted merged ++ tail.1, tail.2)

/-- The pack loop consumes every coefficient. Its emitted bytes have the
expected length, and together with the tail they retain the full input value. -/
theorem pack_loop (w p buf : Nat) (xs : List Nat) (pending : p < 8) :
    let out := packLoop w p buf xs
    out.1.length = (p + w * xs.length) / 8 ∧
    value 8 out.1 + 2 ^ (8 * out.1.length) * out.2 = buf + 2 ^ p * value w xs := by
  induction xs generalizing p buf with
  | nil => simp [packLoop, value, Nat.div_eq_of_lt pending]
  | cons x xs ih =>
    let e := (p + w) / 8
    let r := (p + w) % 8
    let b := buf + 2 ^ p * x
    obtain ⟨hlen, hval⟩ := ih r (b / 2 ^ (8 * e)) (Nat.mod_lt _ (by decide))
    let out := packLoop w r (b / 2 ^ (8 * e)) xs
    change out.1.length = (r + w * xs.length) / 8 at hlen
    change value 8 out.1 + 2 ^ (8 * out.1.length) * out.2 =
      b / 2 ^ (8 * e) + 2 ^ r * value w xs at hval
    change (digits 8 e b ++ out.1).length = (p + w * (xs.length + 1)) / 8 ∧
      value 8 (digits 8 e b ++ out.1) + 2 ^ (8 * (digits 8 e b ++ out.1).length) * out.2 =
      buf + 2 ^ p * value w (x :: xs)
    rw [List.length_append, digits_length]
    have hsplit : 8 * e + r = p + w := by
      simpa [e, r, Nat.add_comm] using Nat.mod_add_div (p + w) 8
    constructor
    · rw [hlen, Nat.mul_succ]
      dsimp [e, r] at *
      omega
    · rw [value_append, digits_length, value_digits, Nat.mul_add, Nat.pow_add]
      rw [Nat.mul_assoc, Nat.add_assoc, ← Nat.mul_add, hval, Nat.mul_add, ← Nat.mul_assoc,
        ← Nat.pow_add, hsplit, Nat.pow_add, value, Nat.mul_add, Nat.mul_assoc]
      rw [← Nat.add_assoc, Nat.mod_add_div]
      simp [b, Nat.add_assoc]

private theorem value_lt (w : Nat) (xs : List Nat) (fit : ∀ x ∈ xs, x < 2 ^ w) :
    value w xs < 2 ^ (w * xs.length) := by
  induction xs with
  | nil => simp [value]
  | cons x xs ih =>
    have hx := fit x (by simp)
    have hy := ih (fun v hv => fit v (by simp [hv]))
    simp only [value, List.length_cons, Nat.mul_succ, Nat.pow_add]
    rw [Nat.mul_comm (2 ^ (w * xs.length)) (2 ^ w)]
    calc
      x + 2 ^ w * value w xs < 2 ^ w + 2 ^ w * value w xs :=
        Nat.add_lt_add_right hx _
      _ ≤ 2 ^ w * 2 ^ (w * xs.length) := by
        rw [Nat.add_comm, ← Nat.mul_succ]
        exact Nat.mul_le_mul_left _ hy

/-- For an entire polynomial the Rust loop drains all pending bits. -/
theorem pack_aligned (w : Nat) (xs : List Nat) (fit : ∀ x ∈ xs, x < 2 ^ w)
    (aligned : (w * xs.length) % 8 = 0) :
    let out := packLoop w 0 0 xs
    out.1.length = w * xs.length / 8 ∧
    out.2 = 0 ∧ value 8 out.1 = value w xs := by
  dsimp only
  obtain ⟨len, hw⟩ := pack_loop w 0 0 xs (by decide)
  simp only [Nat.zero_add, Nat.pow_zero, Nat.one_mul] at len hw
  have eq : 8 * (w * xs.length / 8) = w * xs.length := by
    have h := Nat.mod_add_div (w * xs.length) 8
    omega
  have fit' := value_lt w xs fit
  rw [len, eq] at hw
  have zero : (packLoop w 0 0 xs).2 = 0 := by
    by_cases hz : (packLoop w 0 0 xs).2 = 0
    · exact hz
    · have h := Nat.mul_le_mul_left (2 ^ (w * xs.length)) (Nat.one_le_iff_ne_zero.mpr hz)
      simp only [Nat.mul_one] at h
      omega
  rw [zero, Nat.mul_zero, Nat.add_zero] at hw
  exact ⟨len, zero, hw⟩

/-- Read only enough whole bytes to output the next coefficient, or reject if
the input iterator would run out. The pending count is below eight. -/
def unpackLoop (w : Nat) : Nat → Nat → Nat → List Nat → Option (List Nat)
  | 0, _, _, _ => some []
  | n + 1, p, buf, bytes =>
    let take := (w + 7 - p) / 8
    if take > bytes.length then none else
      let filled := p + 8 * take
      let next := buf + 2 ^ p * value 8 (bytes.take take)
      (unpackLoop w n (filled - w) (next / 2 ^ w) (bytes.drop take)).map
        (List.cons (next % 2 ^ w))

/-- The unpack loop consumes its proven byte budget and is equivalent to
slicing fixed-width digits from the little-endian stream. -/
theorem unpack_loop (w n p buf : Nat) (bytes : List Nat)
    (pending : p < 8) (budget : n * w ≤ p + 8 * bytes.length) :
    unpackLoop w n p buf bytes = some (digits w n (buf + 2 ^ p * value 8 bytes)) := by
  induction n generalizing p buf bytes with
  | zero => rfl
  | succ n ih =>
    let take := (w + 7 - p) / 8
    let used := bytes.take take
    let rest := bytes.drop take
    let next := buf + 2 ^ p * value 8 used
    let filled := p + 8 * take
    let r := filled - w
    let v := next + 2 ^ filled * value 8 rest
    have sufficesBytes : take ≤ bytes.length := by
      dsimp [take]
      rw [Nat.succ_mul] at budget
      omega
    have usedLen : used.length = take := by simp [used, List.length_take, sufficesBytes]
    have filledBounds : w ≤ filled ∧ filled < w + 8 := by
      dsimp [filled, take]
      omega
    have hfill : filled = w + r := by dsimp [r]; omega
    have rBounds : r < 8 := by omega
    have remain : n * w ≤ r + 8 * rest.length := by
      dsimp [rest]
      simp only [List.length_drop]
      rw [Nat.succ_mul] at budget
      dsimp [r, filled] at *
      omega
    have hv : buf + 2 ^ p * value 8 bytes = v := by
      have h : used ++ rest = bytes := List.take_append_drop _ _
      rw [← h, value_append, usedLen]
      dsimp [v, next, filled]
      simp [Nat.pow_add, Nat.mul_add, Nat.mul_assoc, Nat.add_assoc]
    have vExpr : v = next + 2 ^ w * (2 ^ r * value 8 rest) := by
      dsimp [v]
      rw [hfill, Nat.pow_add, Nat.mul_assoc]
    have hmod : v % 2 ^ w = next % 2 ^ w := by
      rw [vExpr]
      simp
    have hdiv : v / 2 ^ w = next / 2 ^ w + 2 ^ r * value 8 rest := by
      rw [vExpr, Nat.add_mul_div_left _ _ (Nat.two_pow_pos w)]
    change (if take > bytes.length then none else
      (unpackLoop w n r (next / 2 ^ w) rest).map (List.cons (next % 2 ^ w))) =
        some (digits w (n + 1) (buf + 2 ^ p * value 8 bytes))
    rw [ite_eq_right (Nat.not_lt.mpr sufficesBytes), ih r _ rest rBounds remain, hv, digits, hmod, hdiv]
    rfl

/-- No over-read and no loss of bits for the fixed FIPS 204 polynomial encodings.
The width is 4/6 for w1, 10 for t1 and 18/20 for z. -/
theorem polynomial_roundtrip (w : Nat) (xs : List Nat) (size : xs.length = 256)
    (fit : ∀ x ∈ xs, x < 2 ^ w) :
    let packed := (packLoop w 0 0 xs).1
    packed.length = 32 * w ∧ unpackLoop w 256 0 0 packed = some xs := by
  have aligned : (w * xs.length) % 8 = 0 := by rw [size, Nat.mul_comm]; omega
  obtain ⟨len, _, val⟩ := pack_aligned w xs fit aligned
  dsimp only
  have len' : (packLoop w 0 0 xs).1.length = 32 * w := by
    rw [len, size, Nat.mul_comm w 256]
    omega
  refine ⟨len', ?_⟩
  rw [unpack_loop w 256 0 0 _ (by decide) (by rw [len']; omega)]
  simp only [Nat.pow_zero, Nat.one_mul, Nat.zero_add]
  rw [val, ← size, digits_value w xs fit]

/-- The native UInt32 append computes the natural-number buffer exactly.
This is used with a coefficient width during packing or a byte during refill. -/
theorem word_append (width p : Nat) (x buf : UInt32)
    (hx : x.toNat < 2 ^ width) (hb : buf.toNat < 2 ^ p)
    (shift : p < 32) (bounded : p + width ≤ 32) :
    (buf ||| (x <<< UInt32.ofNat p)).toNat = buf.toNat + 2 ^ p * x.toNat := by
  obtain ⟨heq, hbound⟩ := append_bits width p x.toNat buf.toNat hx hb bounded
  have hshift : x.toNat <<< p < 2 ^ 32 := by
    rw [Nat.shiftLeft_eq, Nat.mul_comm]
    have hpow : 2 ^ (p + width) ≤ 2 ^ (32 : Nat) :=
      Nat.pow_le_pow_right (by decide) bounded
    rw [Nat.pow_add] at hpow
    exact Nat.lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_left hx (Nat.two_pow_pos p)) hpow
  have hcast : (UInt32.ofNat p).toNat = p := by
    rw [UInt32.toNat_ofNat', Nat.mod_eq_of_lt (by omega)]
  rw [UInt32.toNat_or, UInt32.toNat_shiftLeft, hcast, Nat.mod_eq_of_lt shift,
    Nat.mod_eq_of_lt hshift, heq]

/-- The exact Rust masking and shifting operations, including the narrowing
cast used when writing a byte. -/
theorem word_read (width : Nat) (buf : UInt32) (valid : width < 32) :
    (buf &&& UInt32.ofNat (2 ^ width - 1)).toNat = buf.toNat % 2 ^ width ∧
    (buf >>> UInt32.ofNat width).toNat = buf.toNat / 2 ^ width ∧
    buf.toUInt8.toNat = buf.toNat % 256 := by
  have hw := Nat.pow_lt_pow_right (a := 2) (by decide) valid
  have hmask : 2 ^ width - 1 < 2 ^ 32 := by omega
  simp only [UInt32.toNat_and, UInt32.toNat_ofNat', Nat.mod_eq_of_lt hmask,
    Nat.and_two_pow_sub_one_eq_mod, true_and, UInt32.toNat_shiftRight]
  rw [Nat.mod_eq_of_lt (show width < 2 ^ 32 by omega), Nat.mod_eq_of_lt valid,
    Nat.shiftRight_eq_div_pow]
  exact ⟨rfl, rfl⟩

/-- The only bit widths supplied to the native loops. The width budget covers
both the shift of a newly packed coefficient and a byte refill during unpacking. -/
theorem buffer_budget (w p : Nat)
    (width : w = 4 ∨ w = 6 ∨ w = 10 ∨ w = 18 ∨ w = 20) (pending : p < 8) :
    p + w ≤ 27 ∧ w + 7 ≤ 27 ∧ w < 32 := by omega

/-- The folded norm rejection is equivalent to checking every coefficient. -/
theorem norm_check (zs : List Int) (limit : Nat) (positive : 0 < limit) :
    (zs.foldl (fun acc z => max acc z.natAbs) 0) < limit ↔
      ∀ z ∈ zs, z.natAbs < limit := by
  suffices aux : ∀ (zs : List Int) (acc : Nat),
      zs.foldl (fun a z => max a z.natAbs) acc < limit ↔
        acc < limit ∧ ∀ z ∈ zs, z.natAbs < limit by
    simpa [positive] using aux zs 0
  intro zs acc
  induction zs generalizing acc with
  | nil => simp
  | cons z zs ih =>
    rw [List.foldl_cons, ih, Nat.max_lt]
    simp [and_assoc]

/-- Recover z = gamma1 - word and keep it within the signed i32 range for
each supported signature width. The verifier uses the stricter norm check. -/
theorem response_decode (gamma word : Nat)
    (fits : word < 2 * gamma) :
    1 - (gamma : Int) ≤ (gamma : Int) - (word : Int) ∧
      (gamma : Int) - (word : Int) ≤ (gamma : Int) := by omega

end Dsa.Native.MlWire

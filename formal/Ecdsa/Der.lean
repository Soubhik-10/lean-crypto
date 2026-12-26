import Ecdsa.Common

namespace Ecdsa.Wire
open LeanCrypto

/-- The five UintRef cases, including the single-byte integer zero. -/
def unsigned : Bytes → Option Bytes
  | [] => none
  | a :: t =>
    if a = 0 then
      match t with
      | [] => some [0]
      | b :: _ => if b < 128 then none else some t
    else if a < 128 then some (a :: t) else none

def signed (m : Bytes) : Bytes := if m.headD 0 < 128 then m else 0 :: m

def trim (m : Bytes) := m.dropWhile (· == 0)

theorem sign_padding (u m : Bytes) (nonzero : decode m ≠ 0) :
    unsigned u = some m ↔ u = signed m ∧ trim m = m := by
  constructor
  · intro h
    cases u with
    | nil => simp [unsigned] at h
    | cons a t =>
      by_cases ha : a = 0
      · subst a
        cases t with
        | nil =>
          simp [unsigned] at h
          subst m
          exact (nonzero rfl).elim
        | cons b t =>
          by_cases hb : b < 128
          · simp [unsigned, hb] at h
          have nz : b ≠ 0 := by intro eq; subst b; contradiction
          simp [unsigned, hb] at h
          subst m
          simp [signed, hb, trim, nz]
      · by_cases small : a < 128
        · simp [unsigned, ha, small] at h
          subst m
          simp [signed, trim, small, ha]
        · simp [unsigned, ha, small] at h
  · rintro ⟨rfl,h⟩
    cases m with
    | nil => exact (nonzero rfl).elim
    | cons a t =>
      have nz : a ≠ 0 := by
        intro eq
        subst a
        have hlen := congrArg List.length h
        have bound := (List.dropWhile_sublist (l := t) (· == 0)).length_le
        simp [trim] at hlen
        omega
      by_cases small : a < 128 <;> simp [signed, unsigned, small, nz]

-- Each allowed INTEGER content is at most 67 bytes. The whole payload is
-- at most 138 bytes, so the sequence length needs at most one extra octet.
def sequence (r s : Bytes) : Bytes :=
  let payload := [2, r.length.toUInt8] ++ r ++ [2, s.length.toUInt8] ++ s
  let size := payload.length
  if size < 128 then 48 :: size.toUInt8 :: payload else 48 :: 129 :: size.toUInt8 :: payload

def canonical (r s : Bytes) := sequence (signed (trim r)) (signed (trim s))

theorem writer_bound (r s : Bytes) (hr : r.length ≤ 66) (hs : s.length ≤ 66) :
    (signed (trim r)).length ≤ 67 ∧ (signed (trim s)).length ≤ 67 ∧
    (canonical r s).length ≤ 141 := by
  have bound (xs : Bytes) (h : xs.length ≤ 66) : (signed (trim xs)).length ≤ 67 := by
    have t : (trim xs).length ≤ 66 := Nat.le_trans (List.dropWhile_sublist _).length_le h
    unfold signed
    split <;> simp [List.length_cons] <;> omega
  have a := bound r hr
  have b := bound s hs
  refine ⟨a,b,?_⟩
  simp only [canonical, sequence, List.length_append, List.length_cons, List.length_nil]
  split <;> simp only [List.length_append, List.length_cons, List.length_nil] <;> omega

/-- External TLV contract at the width used by the wrapper. The sequence
    length and both INTEGER lengths must match and there is no trailing input.
    Larger decoded magnitudes fail the Rust guard regardless of the reader. -/
def Reader (read : Bytes → Option (Bytes × Bytes)) : Prop :=
  ∀ packet r s, r.length ≤ 66 → s.length ≤ 66 →
    (read packet = some (r,s) ↔ ∃ a b,
      unsigned a = some r ∧ unsigned b = some s ∧ packet = sequence a b)

/-- The library strips leading zeroes and writes two positive integers in order. -/
def Writer (write : Bytes → Bytes → Bytes) : Prop :=
  ∀ r s, r.length ≤ 66 → s.length ≤ 66 → decode r ≠ 0 → decode s ≠ 0 →
    write r s = canonical r s

private theorem trim_nonzero (xs : Bytes) (nz : decode xs ≠ 0) :
    decode (trim xs) ≠ 0 ∧ trim (trim xs) = trim xs := by
  induction xs with
  | nil => contradiction
  | cons a t ih =>
    by_cases h : a = 0
    · subst a
      simpa [trim] using ih nz
    · simpa [trim, h] using nz

private theorem trim_pad (w : Nat) (m : Bytes) (h : trim m = m) :
    trim (padMagnitude w m) = m := by
  unfold padMagnitude
  generalize w - m.length = n
  induction n with
  | zero => exact h
  | succ n ih => simpa [trim, List.replicate_succ] using ih

theorem der_iff {read : Bytes → Option (Bytes × Bytes)} (rd : Reader read)
    (w n : Nat) (hw : w ≤ 66) (packet bytes : Bytes) :
    der w n (read packet) = some bytes ↔ ∃ r s : Bytes,
      r.length = w ∧ s.length = w ∧ valid n (decode r) ∧ valid n (decode s) ∧
      bytes = r ++ s ∧ packet = canonical r s := by
  constructor
  · intro h
    cases got : read packet with
    | none => rw [got] at h; contradiction
    | some pair =>
      obtain ⟨x,y⟩ := pair
      rw [got, der_accept] at h
      obtain ⟨hx,hy,vx,vy,rfl⟩ := h
      obtain ⟨a,b,ar,bs,rfl⟩ := (rd _ _ _ (Nat.le_trans hx hw) (Nat.le_trans hy hw)).mp got
      obtain ⟨rfl,tx⟩ := (sign_padding a x vx.1).mp ar
      obtain ⟨rfl,ty⟩ := (sign_padding b y vy.1).mp bs
      obtain ⟨rx,dx⟩ := left_pad _ _ hx
      obtain ⟨sy,dy⟩ := left_pad _ _ hy
      exact ⟨_,_,rx,sy,dx.symm ▸ vx,dy.symm ▸ vy,rfl,
        by rw [canonical, trim_pad _ _ tx, trim_pad _ _ ty]⟩
  · rintro ⟨r,s,hr,hs,vr,vs,rfl,rfl⟩
    have bound (xs : Bytes) (len : xs.length = w) : (trim xs).length ≤ 66 :=
      Nat.le_trans (List.dropWhile_sublist _).length_le (len.symm ▸ hw)
    obtain ⟨nr,tr⟩ := trim_nonzero r vr.1
    obtain ⟨ns,ts⟩ := trim_nonzero s vs.1
    have h := (rd (canonical r s) _ _ (bound r hr) (bound s hs)).mpr
      ⟨_,_,(sign_padding _ _ nr).mpr ⟨rfl,tr⟩,(sign_padding _ _ ns).mpr ⟨rfl,ts⟩,rfl⟩
    rw [h]
    exact der_roundtrip w n r s hr hs vr vs

/-- Acceptance is exactly the image of the canonical encoder over valid
    fixed-width signatures. The two halves are the original caller's bytes. -/
theorem signature_iff {read : Bytes → Option (Bytes × Bytes)} {write : Bytes → Bytes → Bytes}
    (rd : Reader read) (wr : Writer write) (w n : Nat) (hw : w ≤ 66) (packet bytes : Bytes) :
    der w n (read packet) = some bytes ↔
      fromSlice w n bytes = some bytes ∧ write (bytes.take w) (bytes.drop w) = packet := by
  rw [der_iff rd w n hw, raw_accept]
  constructor
  · rintro ⟨r,s,hr,hs,vr,vs,rfl,rfl⟩
    have t := List.take_left (l₁ := r) (l₂ := s)
    have d := List.drop_left (l₁ := r) (l₂ := s)
    rw [hr] at t d
    rw [t, d]
    exact ⟨⟨⟨by simp [hr,hs,Nat.two_mul],vr,vs⟩,rfl⟩,wr _ _ (hr.symm ▸ hw) (hs.symm ▸ hw) vr.1 vs.1⟩
  · rintro ⟨⟨⟨len,vr,vs⟩,_⟩,rfl⟩
    have a : (bytes.take w).length = w := by simp [len]; omega
    have b : (bytes.drop w).length = w := by simp [len]; omega
    exact ⟨_,_,a,b,vr,vs,(List.take_append_drop w bytes).symm,
      wr _ _ (a.symm ▸ hw) (b.symm ▸ hw) vr.1 vs.1⟩

theorem both_encodings {read : Bytes → Option (Bytes × Bytes)} {write : Bytes → Bytes → Bytes}
    (rd : Reader read) (wr : Writer write) (w n : Nat) (hw : w ≤ 66) (fit : n ≤ 256^w)
    (r s : Nat) (hr : valid n r) (hs : valid n s) :
    ∀ t, t = s ∨ t = n-s →
      let bytes := encode r w ++ encode t w
      fromSlice w n bytes = some bytes ∧
        der w n (read (write (encode r w) (encode t w))) = some bytes := by
  intro t ht
  have hv : valid n t := by
    rcases ht with rfl | rfl
    · exact hs
    · exact (both_s (w := w) hr hs).2.2.2
  obtain ⟨lr,dr⟩ := codec w r (Nat.lt_of_lt_of_le hr.2 fit)
  obtain ⟨lt,dt⟩ := codec w t (Nat.lt_of_lt_of_le hv.2 fit)
  have a := List.take_left (l₁ := encode r w) (l₂ := encode t w)
  have b := List.drop_left (l₁ := encode r w) (l₂ := encode t w)
  rw [lr] at a b
  dsimp only
  rw [signature_iff rd wr w n hw, raw_accept, a, b, dr, dt]
  have h : (encode r w ++ encode t w).length = 2*w := by simp [lr,lt,Nat.two_mul]
  exact ⟨⟨⟨h,hr,hv⟩,rfl⟩,⟨⟨h,hr,hv⟩,rfl⟩,rfl⟩

end Ecdsa.Wire

module

public import Adapters.Sha2

/-! Shared SHA-384/512 compression reference, FIPS 180-4 §§4.1.3, 4.2.3, 6.4.2. -/
@[expose] public section
namespace Adapters.Sha2

def constants : List UInt64 := [
  0x428a2f98d728ae22, 0x7137449123ef65cd, 0xb5c0fbcfec4d3b2f, 0xe9b5dba58189dbbc,
  0x3956c25bf348b538, 0x59f111f1b605d019, 0x923f82a4af194f9b, 0xab1c5ed5da6d8118,
  0xd807aa98a3030242, 0x12835b0145706fbe, 0x243185be4ee4b28c, 0x550c7dc3d5ffb4e2,
  0x72be5d74f27b896f, 0x80deb1fe3b1696b1, 0x9bdc06a725c71235, 0xc19bf174cf692694,
  0xe49b69c19ef14ad2, 0xefbe4786384f25e3, 0x0fc19dc68b8cd5b5, 0x240ca1cc77ac9c65,
  0x2de92c6f592b0275, 0x4a7484aa6ea6e483, 0x5cb0a9dcbd41fbd4, 0x76f988da831153b5,
  0x983e5152ee66dfab, 0xa831c66d2db43210, 0xb00327c898fb213f, 0xbf597fc7beef0ee4,
  0xc6e00bf33da88fc2, 0xd5a79147930aa725, 0x06ca6351e003826f, 0x142929670a0e6e70,
  0x27b70a8546d22ffc, 0x2e1b21385c26c926, 0x4d2c6dfc5ac42aed, 0x53380d139d95b3df,
  0x650a73548baf63de, 0x766a0abb3c77b2a8, 0x81c2c92e47edaee6, 0x92722c851482353b,
  0xa2bfe8a14cf10364, 0xa81a664bbc423001, 0xc24b8b70d0f89791, 0xc76c51a30654be30,
  0xd192e819d6ef5218, 0xd69906245565a910, 0xf40e35855771202a, 0x106aa07032bbd1b8,
  0x19a4c116b8d2d0c8, 0x1e376c085141ab53, 0x2748774cdf8eeb99, 0x34b0bcb5e19b48a8,
  0x391c0cb3c5c95a63, 0x4ed8aa4ae3418acb, 0x5b9cca4f7763e373, 0x682e6ff3d6b2b8a3,
  0x748f82ee5defb2fc, 0x78a5636f43172f60, 0x84c87814a1f0ab72, 0x8cc702081a6439ec,
  0x90befffa23631e28, 0xa4506cebde82bde9, 0xbef9a3f7b2c67915, 0xc67178f2e372532b,
  0xca273eceea26619c, 0xd186b8c721c0c207, 0xeada7dd6cde0eb1e, 0xf57d4f7fee6ed178,
  0x06f067aa72176fba, 0x0a637dc5a2c898a6, 0x113f9804bef90dae, 0x1b710b35131c471b,
  0x28db77f523047d84, 0x32caab7b40c72493, 0x3c9ebe0a15c9bebc, 0x431d67c49c100d4c,
  0x4cc5d4becb3e42b6, 0x597f299cfc657e2a, 0x5fcb6fab3ad6faec, 0x6c44198c4a475817]

/-- Integer bounds on the fractional cube roots of the first eighty primes. -/
theorem round_constants :
    let primes : List Nat := [
  2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53,
  59, 61, 67, 71, 73, 79, 83, 89, 97, 101, 103, 107, 109, 113, 127, 131,
  137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223,
  227, 229, 233, 239, 241, 251, 257, 263, 269, 271, 277, 281, 283, 293, 307, 311,
  313, 317, 331, 337, 347, 349, 353, 359, 367, 373, 379, 383, 389, 397, 401, 409]
    constants.length = 80 ∧
    List.zipWith (fun k p =>
      let whole := if p < 8 then 1 else if p < 27 then 2 else if p < 64 then 3
        else if p < 125 then 4 else if p < 216 then 5 else if p < 343 then 6 else 7
      let x := whole * 2^64 + k.toNat
      decide (x^3 ≤ p * 2^192 ∧ p * 2^192 < (x+1)^3)) constants primes =
      List.replicate 80 true := by
  decide +kernel

def rotr (x : UInt64) (n : Nat) : UInt64 := ⟨x.toBitVec.rotateRight n⟩

def small0 (x : UInt64) := rotr x 1 ^^^ rotr x 8 ^^^ (x >>> 7)
def small1 (x : UInt64) := rotr x 19 ^^^ rotr x 61 ^^^ (x >>> 6)

def nextWord (w : List UInt64) (t : Nat) :=
  small1 (w.getD (t-2) 0) + w.getD (t-7) 0 + small0 (w.getD (t-15) 0) + w.getD (t-16) 0

def extend (input : List UInt64) : Nat → List UInt64
  | 0 => input
  | n+1 =>
    let w := extend input n
    w ++ [nextWord w w.length]

def schedule (input : List UInt64) := extend input 64

/-- The sixteen loaded words are preserved. Every later word satisfies
the recurrence in the completed schedule and reads only earlier entries. -/
theorem schedule_words (input : List UInt64) (h : input.length = 16) :
    let w := schedule input
    w.length = 80 ∧ w.take 16 = input ∧
    ∀ t, 16 ≤ t → t < 80 → w.getD t 0 = nextWord w t := by
  suffices ∀ n, let w := extend input n
      w.length = 16+n ∧ w.take 16 = input ∧
      ∀ t, 16 ≤ t → t < 16+n → w.getD t 0 = nextWord w t from this 64
  intro n
  induction n with
  | zero => exact ⟨h, List.take_of_length_le (by simp [extend, h]), fun t hlo hhi => False.elim (by omega)⟩
  | succ n ih =>
    obtain ⟨len, hPrefix, recurs⟩ := ih
    let w := extend input n
    let last := nextWord w w.length
    have bound : w.length = 16+n := len
    have old (i : Nat) (hi : i < w.length) : (w ++ [last]).getD i 0 = w.getD i 0 := by
      simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hi]
    simp only [extend]
    refine ⟨by simp [len, Nat.add_assoc], ?_, ?_⟩
    · rw [List.take_append_of_le_length (by omega : 16 ≤ (extend input n).length)]
      exact hPrefix
    · intro t hlo hhi
      change (w ++ [last]).getD t 0 = nextWord (w ++ [last]) t
      have eq : nextWord (w ++ [last]) t = nextWord w t := by
        unfold nextWord
        rw [old _ (by omega), old _ (by omega), old _ (by omega), old _ (by omega)]
      rw [eq]
      by_cases past : t < w.length
      · rw [old t past]
        exact recurs t hlo (by omega)
      · rw [show t = w.length by omega, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega)]
        simp [last]

def roundStep (s : State) (k w : UInt64) : State :=
  let a := s[0]
  let b := s[1]
  let c := s[2]
  let e := s[4]
  let f := s[5]
  let g := s[6]
  let choose := (e &&& f) ^^^ (~~~e &&& g)
  let majority := (a &&& b) ^^^ (a &&& c) ^^^ (b &&& c)
  let t1 := s[7] + (rotr e 14 ^^^ rotr e 18 ^^^ rotr e 41) + choose + k + w
  let t2 := (rotr a 28 ^^^ rotr a 34 ^^^ rotr a 39) + majority
  #v[t1+t2, a, b, c, s[3]+t1, e, f, g]

def rounds (s : State) (w : List UInt64) (n : Nat) : State :=
  (List.range n).foldl (fun v i => roundStep v (constants.getD i 0) (w.getD i 0)) s

/-- Each of the eighty steps reads the actual constant and schedule word. -/
theorem round_at (s : State) (input : List UInt64) (h : input.length = 16)
    (i : Nat) (hi : i < 80) :
    let w := schedule input
    rounds s w (i+1) = roundStep (rounds s w i)
      (constants[i]'(show i < constants.length from hi))
      (w[i]'(by change i < (schedule input).length; rw [(schedule_words input h).1]; exact hi)) := by
  have hw : i < (schedule input).length := by rw [(schedule_words input h).1]; exact hi
  have hk : i < constants.length := hi
  simp only [rounds, List.range_succ, List.foldl_append, List.foldl_cons, List.foldl_nil,
    List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hw, List.getElem?_eq_getElem hk, Option.getD_some]

def compressBlock : Compress := fun s input => Vector.zipWith (· + ·) s (rounds s (schedule input) 80)

theorem feed_forward (s : State) (input : List UInt64) (i : Nat) (hi : i < 8) :
    (compressBlock s input)[i].toNat =
      (s[i].toNat + (rounds s (schedule input) 80)[i].toNat) % 2^64 := by
  rw [compressBlock, Vector.getElem_zipWith, UInt64.toNat_add]

end Adapters.Sha2

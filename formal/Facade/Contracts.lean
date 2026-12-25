import Facade.Rust

namespace Facade

open LeanCrypto

theorem schemes :
    Rust.p384 = (384,384,false) ∧ Rust.p521 = (521,521,false) ∧
    Rust.p384.1 ≠ Rust.p521.1 := by decide

variable {K R E : Type} {n : Nat}
  (sign : K → Bytes → R → Except E (Field n) × R) (borrowError : E)
  (key : K → Bool → Bytes) (verify : Bytes → Bytes → Bytes → Bool)

theorem uncompressed (k : K) :
    key k Rust.p384.2.2 = key k false ∧ key k Rust.p521.2.2 = key k false := by
  rw [schemes.1, schemes.2.1]
  exact ⟨rfl, rfl⟩

theorem busy (k : K) (msg : Bytes) (rng : R) :
    Rust.sign sign borrowError false k msg rng = (.error borrowError, rng) := by rfl

theorem forwarded (k : K) (msg : Bytes) (rng : R) :
    Rust.sign sign borrowError true k msg rng = sign k msg rng := by rfl

theorem failed (k : K) (msg : Bytes) (rng next : R) (err : E)
    (h : sign k msg rng = (.error err, next)) :
    Rust.sign sign borrowError true k msg rng = (.error err, next) := by
  rw [forwarded, h]

-- The second borrow observes the RNG returned by the first backend call,
-- even if that call returned an error after consuming randomness.
theorem successive (k : K) (m₁ m₂ : Bytes) (rng : R) (result : Except E (Field n)) (next : R)
    (h : sign k m₁ rng = (result,next)) :
    Rust.sign sign borrowError true k m₂ (Rust.sign sign borrowError true k m₁ rng).2 =
    sign k m₂ next := by
  rw [forwarded, forwarded, h]

theorem verdict (pk msg raw : Bytes) :
    Rust.verify verify pk msg raw = verify pk msg raw := by rfl

theorem roundtrip
    (correct : ∀ k msg rng raw next, sign k msg rng = (.ok raw,next) →
      verify (key k false) msg raw.toList = true)
    (tag : Nat × Nat × Bool) (curve : tag = Rust.p384 ∨ tag = Rust.p521)
    (available : Bool) (k : K) (msg : Bytes) (rng next : R) (raw : Field n)
    (h : Rust.sign sign borrowError available k msg rng = (.ok raw,next)) :
    available = true ∧ Rust.verify verify (key k tag.2.2) msg raw.toList = true := by
  cases available
  · rw [busy] at h
    cases h
  · rw [forwarded] at h
    have vk : key k tag.2.2 = key k false := by
      rcases curve with htag | htag
      · rw [htag, (uncompressed key k).1]
      · rw [htag, (uncompressed key k).2]
    exact ⟨rfl, by rw [verdict, vk]; exact correct k msg rng raw next h⟩

end Facade

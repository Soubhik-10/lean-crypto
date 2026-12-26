module
public import Dsa.Native.SlhEngine

@[expose] public section
namespace Dsa.Native.SlhWrapper
open LeanCrypto Dsa.Slh RustSlhApi

theorem domains : [wotsHash, wotsPk, tree, forsTree, forsRoots, wotsPrf, forsPrf] =
    [0, 1, 2, 3, 4, 5, 6] := by decide

variable {n w : Nat} {Sig E : Type} (b : Dsa.Slh.Engine n w Sig Unit)
  (sk : Secret n) (pk : Public n) (msg ctx raw : Bytes)
  (rng : (size : Nat) → Except E (Field size))

theorem key_generation (seed prf p : Field n) :
    newKey b seed prf p = (new b seed prf p).toList := by
  simp [newKey, new]

theorem raw_keys :
    importBytes (4 * n) raw = tryFrom (4 * n) () raw ∧
    importBytes (2 * n) raw = tryFrom (2 * n) () raw ∧
    exportBytes sk = sk.toList ∧ publicKey sk = (verifyingKey sk).toList ∧
    exportBytes pk = pk.toList ∧ debugKey sk = debug sk := by
  exact ⟨rfl, rfl, rfl, by simp [publicKey, verifyingKey], rfl, rfl⟩

/-- Checked import preserves exactly the encodings whose embedded root matches. -/
theorem checked_import (root : Bytes → Bytes → Bytes) :
    checkedImport n root raw = some sk ↔ raw = sk.toList ∧
      (publicKey sk).drop n = root (sk.toList.take n) ((publicKey sk).take n) := by
  rw [← parse_iff]
  cases h : parse (4 * n) raw with
  | none => simp [checkedImport, h]
  | some key =>
    by_cases ok : (publicKey key).drop n = root (key.toList.take n) ((publicKey key).take n)
    · simp only [checkedImport, h, ite_eq_left ok, Option.some.injEq]
      exact ⟨fun e => ⟨e, e ▸ ok⟩, And.left⟩
    · simp only [checkedImport, h, ite_eq_right ok, Option.some.injEq]
      exact iff_of_false (by simp) (by rintro ⟨rfl, eq⟩; exact ok eq)

/-- The two message hashes have different prefixes and the same pure-mode suffix. -/
theorem framing (first second : Bytes) :
    message first second msg ctx = first ++ second ++ frame ctx msg := rfl

theorem deterministic :
    signInto b sk msg ctx none w = signWithContext b sk msg ctx := by
  by_cases h : ctx.length < 256
  · simp [signInto, signWithContext, h, show ¬ 255 < ctx.length by omega, frame]
  · simp [signInto, signWithContext, h, show 255 < ctx.length by omega]

theorem randomized :
    randomizedInto b sk msg ctx rng w = signRandomized b sk msg ctx rng := by
  by_cases h : ctx.length < 256
  · cases hr : rng n <;>
      simp [randomizedInto, signInto, signRandomized, h, hr, show ¬ 255 < ctx.length by omega, frame]
  · simp [randomizedInto, signRandomized, h, show 255 < ctx.length by omega]

theorem before_draw (len : Nat) (bad : 255 < ctx.length ∨ len ≠ w) :
    randomizedInto b sk msg ctx rng len = (none, .error ()) ∧
    signInto b sk msg ctx none len = .error () := by
  simp [randomizedInto, signInto, bad]

theorem draw_failure (short : ctx.length < 256) {e : E} (err : rng n = .error e) :
    randomizedInto b sk msg ctx rng w = (some n, .error ()) := by
  rw [randomized]
  exact rng_failure b rng sk msg ctx short err

theorem verification :
    verify b pk msg ctx raw = verifyWithContext b pk msg ctx raw := by
  by_cases h : ctx.length < 256
  · by_cases hw : raw.length = w
    · simp [verify, verifyWithContext, hw, h, show ¬ 255 < ctx.length by omega, frame]
    · rw [wrong_length b _ _ _ _ hw]
      simp [verify, hw]
  · simp [verify, verifyWithContext, h, show 255 < ctx.length by omega]

/-- Arbitrary exact-width imports still have a verdict. Only the correctness implication
requires a generated or consistent secret. -/
def Refines (b : Dsa.Slh.Engine n w Sig Unit) : Prop :=
  ∀ (sk : Secret n) (pk : Public n) (msg ctx raw : Bytes),
    verify b pk msg ctx raw = verifyWithContext b pk msg ctx raw ∧
    signInto b sk msg ctx none w = signWithContext b sk msg ctx ∧
    ∀ {E : Type} (rng : (size : Nat) → Except E (Field size)),
    randomizedInto b sk msg ctx rng w = signRandomized b sk msg ctx rng ∧
    ∀ (sig : Field w), Valid b sk →
      (signInto b sk msg ctx none w = .ok sig ∨
       (randomizedInto b sk msg ctx rng w).2 = .ok sig) →
        verify b (verifyingKey sk) msg ctx (exportBytes sig) = true

theorem refines (correct : Correct b) : Refines b := by
  intro key pub m c s
  refine ⟨verification b pub m c s, deterministic b key m c, ?_⟩
  intro E draw
  refine ⟨randomized b key m c draw, ?_⟩
  intro sig valid ok
  rw [verification]
  rw [deterministic, randomized] at ok
  exact ok.elim (signed_verifies b correct valid) (randomized_verifies b draw correct valid)

/-- No success assumption is needed for the pure engine on valid lengths.
This covers arbitrary imported encodings, even when their roots disagree. -/
theorem outcomes {p : SlhParams} (v : Slh.Engine.Supported p) (shake : Slh.Engine.Shake)
    (key : Secret p.n) (len : Nat) :
    let api := Slh.Engine.engine shake v
    ((signInto api key msg ctx none len).toOption.isSome = true ↔
      ctx.length ≤ 255 ∧ len = RustSlh.signatureLen p) ∧
    ((randomizedInto api key msg ctx rng len).2.toOption.isSome = true ↔
      ctx.length ≤ 255 ∧ len = RustSlh.signatureLen p ∧ (rng p.n).toOption.isSome = true) := by
  dsimp only
  by_cases h : 255 < ctx.length ∨ len ≠ RustSlh.signatureLen p
  · have bad : ¬(ctx.length ≤ 255 ∧ len = RustSlh.signatureLen p) := by omega
    simp only [randomizedInto, signInto, ite_eq_left h]
    simp [bad, ← and_assoc, Except.toOption]
  · have ok : ctx.length ≤ 255 ∧ len = RustSlh.signatureLen p := by omega
    cases hr : rng p.n <;> simp [randomizedInto, signInto, hr, Slh.Engine.engine,
      Except.map, Except.toOption, ok.1, ok.2, Nat.not_lt.mpr ok.1]

/-- The same key and the same random draw produce the same bytes. This
includes the rejection branches and whether a draw was requested. -/
def Prepared (p : SlhParams) (width : Nat) : Prop :=
  width = cacheLen p ∧
  ∀ (v : Slh.Engine.Supported p) (shake : Slh.Engine.Shake),
    (∀ seed prf pub, (Slh.Engine.prepare shake v
      (new (Slh.Engine.engine shake v) seed prf pub) width).isSome) ∧
    ∀ (sk : Secret p.n) (saved : Bytes), Slh.Engine.prepare shake v sk width = some saved →
    ∀ (msg ctx : Bytes) (len : Nat) {E : Type} (draw : (size : Nat) → Except E (Field size)),
      let cached := Slh.Engine.preparedEngine shake v saved
      let ordinary := Slh.Engine.engine shake v
      signInto cached sk msg ctx none len = signInto ordinary sk msg ctx none len ∧
      randomizedInto cached sk msg ctx draw len = randomizedInto ordinary sk msg ctx draw len

theorem prepared {p : SlhParams} {width : Nat} (hw : width = cacheLen p) :
    Prepared p width := by
  subst width
  refine ⟨rfl, fun v shake => ⟨Slh.Engine.generated_ready shake v, ?_⟩⟩
  intro key saved ok m c len E draw
  simp only [randomizedInto, signInto, Slh.Engine.prepared_sign shake v key ok]
  exact ⟨rfl, rfl⟩

def Source (p : SlhParams) (widths : Nat × Nat × Nat × Nat) : Prop :=
  widths = (p.n, 4 * p.n, 2 * p.n, RustSlh.signatureLen p) ∧
  ∃ v : Slh.Engine.Supported p, ∀ shake : Slh.Engine.Shake,
    Refines (Slh.Engine.engine shake v) ∧ Roundtrip (Slh.Engine.engine shake v)

theorem source {p : SlhParams} (v : Slh.Engine.Supported p) {widths : Nat × Nat × Nat × Nat}
    (sizes : widths = (p.n, 4 * p.n, 2 * p.n, RustSlh.signatureLen p)) : Source p widths :=
  ⟨sizes, v, fun shake => ⟨refines _ (Slh.Engine.correct shake v),
    generated_roundtrip _ (Slh.Engine.correct shake v)⟩⟩

end Dsa.Native.SlhWrapper

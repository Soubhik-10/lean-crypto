module

public import LeanCrypto.Bytes

@[expose] public section
namespace LeanCrypto

/-- Fixed-width wire format with an optional second, content-dependent check. -/
structure Codec (α : Type) (n : Nat) where
  encode : α → Field n
  decode : Field n → Option α
  roundtrip : ∀ x, decode (encode x) = some x
  canonical : ∀ {v x}, decode v = some x → encode x = v

namespace Codec
variable {α : Type} {n : Nat} (c : Codec α n)

def field (size : Nat) : Codec (Field size) size :=
  ⟨id, some, fun _ => rfl, fun h => (Option.some.inj h).symm⟩

def read (xs : Bytes) : Option α := (parse n xs).bind c.decode

theorem wrong_length {xs : Bytes} (h : xs.length ≠ n) : c.read xs = none := by
  rw [read, parse_wrong_length h]
  rfl

theorem read_iff {xs : Bytes} {x : α} : c.read xs = some x ↔ xs = (c.encode x).toList := by
  constructor
  · intro h
    obtain ⟨v, hv, hx⟩ := Option.bind_eq_some_iff.mp h
    rw [c.canonical hx]
    exact parse_iff.mp hv
  · rintro rfl
    simp [read, parse_exact, c.roundtrip]

end Codec

/-- A typed signing interface. Correctness of a particular backend is a separate premise. -/
structure Backend (Secret Key Message Sig Error : Type) where
  publicKey : Secret → Key
  sign : Secret → Message → Except Error Sig
  verify : Key → Message → Sig → Bool

namespace Backend
variable {Secret Key Message Sig Error : Type} {n : Nat}
  (b : Backend Secret Key Message Sig Error) (c : Codec Sig n)

def Correct : Prop :=
  ∀ sk m s, b.sign sk m = .ok s → b.verify (b.publicKey sk) m s = true

def signBytes (sk : Secret) (m : Message) : Except Error (Field n) :=
  (b.sign sk m).map c.encode

def verifyBytes (pk : Key) (m : Message) (xs : Bytes) : Bool :=
  (c.read xs).any (b.verify pk m)

theorem failure {sk : Secret} {m : Message} {e : Error} (h : b.sign sk m = .error e) :
    b.signBytes c sk m = .error e := by rw [signBytes, h]; rfl

theorem malformed (pk : Key) (m : Message) {xs : Bytes} (h : c.read xs = none) :
    b.verifyBytes c pk m xs = false := by rw [verifyBytes, h]; rfl

theorem verify_encoded (pk : Key) (m : Message) (s : Sig) :
    b.verifyBytes c pk m (c.encode s).toList = b.verify pk m s := by
  rw [verifyBytes, (c.read_iff).mpr rfl]
  rfl

theorem roundtrip (correct : b.Correct) {sk : Secret} {m : Message} {raw : Field n}
    (h : b.signBytes c sk m = .ok raw) :
    b.verifyBytes c (b.publicKey sk) m raw.toList = true := by
  unfold signBytes at h
  cases hs : b.sign sk m with
  | error e => simp [hs, Except.map] at h
  | ok s =>
    rw [hs] at h
    cases h
    exact (b.verify_encoded c _ _ s).trans (correct sk m s hs)

/-- Connect a source verifier to a typed model by checking just its two parser branches.
The result constructor can be a translator's successful return or the identity. -/
theorem verify_refines {Result : Type} (actual : Bytes → Result) (ret : Bool → Result)
    (pk : Key) (m : Message)
    (reject : ∀ xs, c.read xs = none → actual xs = ret false)
    (accept : ∀ s, actual (c.encode s).toList = ret (b.verify pk m s)) (xs : Bytes) :
    actual xs = ret (b.verifyBytes c pk m xs) := by
  cases h : c.read xs with
  | none => rw [b.malformed c pk m h, reject xs h]
  | some s => rw [c.read_iff.mp h, b.verify_encoded, accept]

end Backend

/-- Pure-mode framing used by signature schemes with a one-byte context length. -/
def frame (context message : Bytes) : Bytes :=
  0 :: context.length.toUInt8 :: (context ++ message)

theorem frame_injective {a b m n : Bytes} (ha : a.length < 256) (hb : b.length < 256)
    (h : frame a m = frame b n) : a = b ∧ m = n := by
  simp only [frame, List.cons.injEq, true_and] at h
  have len := congrArg UInt8.toNat h.1
  simp [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at len
  exact List.append_inj h.2 len

end LeanCrypto

module

public import LeanCrypto.Signature

@[expose] public section
namespace Adapters.V160
open LeanCrypto

abbrev PublicKey := Field 40
abbrev Message := Field 40
abbrev Signature := Field 6772

def context := "leanSPHINCS:160-v1".toUTF8.data.toList

/-- The digest receives the entire message, including bytes 36 through 39. -/
theorem digest_input (rho : Field 20) (pk : PublicKey) (m : Message) :
    rho.toList ++ pk.toList ++ frame context m.toList =
      rho.toList ++ pk.toList ++ [0, 18] ++ context ++ m.toList ∧
    (rho.toList ++ pk.toList ++ frame context m.toList).drop 80 = m.toList := by
  have size : context.length = 18 := by decide
  have h : (rho.toList ++ pk.toList ++ [0, 18] ++ context).length = 80 := by
    simp [size]
  have framed : rho.toList ++ pk.toList ++ frame context m.toList =
      rho.toList ++ pk.toList ++ [0, 18] ++ context ++ m.toList := by
    simp [frame, size, List.append_assoc]
  exact ⟨framed, by rw [framed, ← h, List.drop_left]⟩

/- Model the slice guard and final comparison in v160::verify. Recovery is a parameter. -/
variable (recover : PublicKey → Message → Bytes → Option (Field 20))

def matchesRoot (pk : PublicKey) (root : Option (Field 20)) : Bool :=
  root.any fun r => r.toList == pk.toList.drop 20

def verify (pk : PublicKey) (m : Message) (xs : Bytes) : Bool :=
  xs.length == 6772 && matchesRoot pk (recover pk m xs)

variable {Secret Error : Type} (key : Secret → PublicKey)
  (sign : Secret → Message → Except Error Signature)

def backend : Backend Secret PublicKey Message Signature Error where
  publicKey := key
  sign := sign
  verify pk m s := matchesRoot pk (recover pk m s.toList)

theorem verify_slice (pk : PublicKey) (m : Message) (xs : Bytes) :
    verify recover pk m xs =
      (backend recover key sign).verifyBytes (Codec.field 6772) pk m xs := by
  apply (backend recover key sign).verify_refines (Codec.field 6772) (verify recover pk m) id pk m
  · intro raw bad
    by_cases h : raw.length = 6772
    · simp [Codec.read, Codec.field, parse, h] at bad
    · simp [verify, h]
  · intro s
    simp [verify, backend, Codec.field]

theorem signed_verifies (correct : (backend recover key sign).Correct)
    {sk : Secret} {m : Message} {s : Signature} (ok : sign sk m = .ok s) :
    verify recover (key sk) m s.toList = true := by
  rw [verify_slice recover key sign]
  apply (backend recover key sign).roundtrip (Codec.field 6772) correct (sk := sk)
  simp [Backend.signBytes, backend, ok, Except.map, Codec.field]

end Adapters.V160

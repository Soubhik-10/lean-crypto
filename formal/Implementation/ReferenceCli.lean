import Statement.LeanSphincs

/-! Byte parsing and corpus handling for the pinned statement. No alternate signature algorithm. -/
namespace SignatureKat
open HashSig

def keccak (state : LeanVM.Semantics.KeccakState) : StateM Unit LeanVM.Semantics.KeccakState :=
  pure (LeanVM.Semantics.keccakF1600 state)

def hexDigit (c : Char) : Option Nat :=
  if '0' ≤ c ∧ c ≤ '9' then some (c.toNat - '0'.toNat)
  else if 'a' ≤ c ∧ c ≤ 'f' then some (c.toNat - 'a'.toNat + 10)
  else if 'A' ≤ c ∧ c ≤ 'F' then some (c.toNat - 'A'.toNat + 10)
  else none

def hexBytes (s : String) : Option (List UInt8) := do
  let s := if s.startsWith "0x" then (s.drop 2).toString else s
  let rec go : List Char → Option (List UInt8)
    | [] => some []
    | a :: b :: rest => do
        let hi ← hexDigit a
        let lo ← hexDigit b
        return UInt8.ofNat (16 * hi + lo) :: (← go rest)
    | [_] => none
  go s.toList

def hexOf (bytes : List UInt8) : String :=
  let digit (n : Nat) : Char := "0123456789abcdef".toList[n]!
  "0x" ++ String.ofList (bytes.flatMap fun b => [digit (b.toNat / 16), digit (b.toNat % 16)])

def field (lines : List String) (name : String) : Option String := do
  let line ← lines.find? (·.startsWith (name ++ ": '"))
  let value := (line.drop (name.length + 3)).toString
  if value.endsWith "'" then some (value.dropEnd 1).toString else none

def expected (lines : List String) : Option String := field lines "output"

def bitVecOf (n : Nat) (bytes : List UInt8) : Option (BitVec (8 * n)) :=
  if bytes.length = n then some (ofLittleEndianBytes n bytes) else none

def vectorOf (n : Nat) (bytes : List UInt8) : Option (Vector UInt8 n) :=
  if h : bytes.length = n then some ⟨bytes.toArray, by simpa using h⟩ else none

def publicKeyOf (bytes : List UInt8) : Option Sphincs.PublicKey :=
  (vectorOf 36 bytes).map .mk

def secretKeyOf (bytes : List UInt8) : Option Sphincs.SecretKey :=
  (vectorOf 32 bytes).map .mk

def messageOf (bytes : List UInt8) : Option Message := (vectorOf 36 bytes).map .mk

def signatureOf (bytes : List UInt8) : Option Sphincs.Signature :=
  (vectorOf Sphincs.signatureByteCount bytes).map .mk

def runPublic (kind : String) (lines : List String) : Option String := do
  let raw (name : String) := (field lines name).bind hexBytes
  match kind with
  | "key_gen" =>
    let seed ← (← raw "seed") |> secretKeyOf
    let key := (Sphincs.KeyGenerationAndSigning.keygen (m := StateM Unit) keccak seed).run' ()
    return hexOf key.bytes.toList
  | "sign" =>
    let seed ← (← raw "seed") |> secretKeyOf
    let message ← (← raw "message") |> messageOf
    let signature ← (Sphincs.KeyGenerationAndSigning.sign (m := StateM Unit) keccak seed message).run' ()
    return hexOf signature.bytes.toList
  | "verify" =>
    let key ← (← raw "public_key") |> publicKeyOf
    let message ← (← raw "message") |> messageOf
    let signature ← (← raw "signature") |> signatureOf
    return toString ((Sphincs.Verification.verify (m := StateM Unit) keccak key message signature).run' ())
  | _ => none

def compareDirectory (directory : System.FilePath) (kinds : List String)
    (run : String → List String → Option String) : IO UInt32 := do
  let mut mismatches : Nat := 0
  for kind in kinds do
    let folder := directory / kind
    unless ← folder.isDir do
      IO.eprintln s!"missing corpus directory: {kind}"
      return 2
    let cases := ((← folder.readDir).map (·.path)).qsort (·.toString < ·.toString)
    if cases.isEmpty then
      IO.eprintln s!"empty corpus directory: {kind}"
      return 2
    for case in cases do
      let lines := (← IO.FS.readFile (case / "data.yaml")).splitOn "\n"
      let got := run kind lines
      if got == expected lines then
        IO.println s!"sphincs {kind} {case.fileName.getD ""}: ok"
      else
        IO.println s!"sphincs {kind} {case.fileName.getD ""}: MISMATCH expected {repr (expected lines)}, got {repr got}"
        mismatches := mismatches + 1
  IO.println s!"{mismatches} mismatches"
  return if mismatches = 0 then 0 else 1
end SignatureKat

import Implementation.Algorithms
import Implementation.ReferenceCli

namespace Implementation.Compare
open HashSig (littleEndianBytes ofLittleEndianBytes bigEndianBytes)
open Sphincs SignatureKat

def runCase (kind : String) (lines : List String) : Option String := do
  let raw (key : String) := (field lines key).bind hexBytes
  let nat (key : String) := (field lines key).bind String.toNat?
  match kind with
  | "indices" =>
    let index ← nat "index"
    if h : index < 2 ^ indexBits then
      let i : Index := ⟨index, h⟩
      return String.intercalate ";" ((List.finRange layerCount).map fun layer =>
        s!"{(leafOfIndex layer i).val},{(treeOfIndex layer i).val}")
    else none
  | "codeword" =>
    let code ← (← raw "code") |> bitVecOf 18
    let digits ← TargetSum.decodeDigest code
    return hexOf (List.ofFn fun i => UInt8.ofNat (digits i).val)
  | "digest" =>
    let pk ← (← raw "public_key") |> publicKeyOf
    let message ← (← raw "message") |> messageOf
    let randomizer ← (← raw "randomizer") |> bitVecOf 18
    let digest := (Verification.messageDigest (m := StateM Unit) keccak pk.fields randomizer message).run' ()
    return hexOf (littleEndianBytes 39 digest)
  | "wots" | "wots_sign" =>
    let pk ← (← raw "public_key") |> publicKeyOf
    let l ← nat "layer"
    let t ← nat "tree"
    let e ← nat "leaf"
    let message ← (← raw "message") |> bitVecOf 18
    if hl : l < layerCount then
      if ht : t < 2 ^ indexBits then
        if he : e < 2 ^ layerHeight topLayer then
          let layer : Layer := ⟨l, hl⟩
          let tree : TreeIndex := ⟨t, ht⟩
          let leaf : TreeLeafIndex := ⟨e, he⟩
          if kind = "wots" then
            let bytes ← raw "signature"
            if bytes.length != 1300 then none else do
              let counter := ofBigEndianBytes 4 (bytes.take 4)
              let values := digestsOfPayload chainCount (bytes.drop 4)
              let result := (Verification.otsLeaf (m := StateM Unit) keccak pk.fields.publicSeed layer tree leaf
                message counter values).run' ()
              return hexOf (littleEndianBytes 18 (← result))
          else
            let seed ← (← raw "seed") |> secretKeyOf
            let limit ← nat "limit"
            if limit > encodingAttemptLimit then none else do
              let key : KeyGenerationAndSigning.ExpandedKey := ⟨seed, 0, pk.fields.publicSeed⟩
              let (counter, values) ← (KeyGenerationAndSigning.otsSignFrom (m := StateM Unit)
                keccak key layer tree leaf message limit 0).run' ()
              return hexOf (bigEndianBytes 4 counter ++ digestsPayload values)
        else none
      else none
    else none
  | "fors" =>
    let pk ← (← raw "public_key") |> publicKeyOf
    let digest ← (← raw "digest") |> bitVecOf 39
    let bytes ← raw "opening"
    if bytes.length != forsOpeningByteCount then none else do
      let opening := fun i : ForsTreeIndex => ForsTreeOpening.ofBytes
        ((bytes.drop (forsTreeOpeningByteCount * i.val)).take forsTreeOpeningByteCount)
      let result := (Verification.forsRecover (m := StateM Unit) keccak pk.fields.publicSeed
        (digestIndex digest) (digestForsLeaves digest) opening).run' ()
      return hexOf (littleEndianBytes 18 result)
  | "path" =>
    let pk ← (← raw "public_key") |> publicKeyOf
    let height ← nat "height"
    let position ← nat "position"
    let value ← (← raw "node") |> bitVecOf 18
    let bytes ← raw "path"
    if bytes.length != 18 * height then none else do
      let result := (foldPath (m := StateM Unit) (fun level parent =>
        Verification.addressedHash keccak pk.fields.publicSeed (makeAddress 2 0 .tree 0 (level + 1) parent))
        position (fun level => ofLittleEndianBytes 18 ((bytes.drop (18 * level)).take 18)) height value).run' ()
      return hexOf (littleEndianBytes 18 result)
  | _ => none
end Implementation.Compare

def main (args : List String) : IO UInt32 := do
  let [directory] := args | do
    IO.eprintln "usage: implementation-kat CORPUS_DIR"
    return 2
  SignatureKat.compareDirectory (System.FilePath.mk directory / "components")
    ["indices", "codeword", "digest", "wots", "wots_sign", "fors", "path"]
    Implementation.Compare.runCase

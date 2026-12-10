import Implementation.Algorithms
import Implementation.ReferenceCli

namespace Implementation.Compare
open Sphincs SignatureKat

private abbrev π := LeanVM.Semantics.keccakF1600

def runCase (kind : String) (lines : List String) : Option String := do
  let raw (key : String) := (field lines key).bind hexBytes
  let sized (key : String) (n : Nat) := (raw key).filter (fun b => b.length == n)
  let nat (key : String) := (field lines key).bind String.toNat?
  match kind with
  | "indices" =>
    let index ← nat "index"
    guard (index < 2^28)
    return String.intercalate ";" ((List.range 3).map fun l =>
      let (tree,leaf) := position index l
      s!"{leaf},{tree}")
  | "codeword" =>
    let code ← sized "code" 18
    let ds := digitsOfHash (code ++ List.replicate 14 0)
    return if ds.sum == targetSum then hexOf (ds.map Nat.toUInt8) else "null"
  | "digest" =>
    let pk ← sized "public_key" 36
    let message ← sized "message" 36
    let rho ← sized "randomizer" valueBytes
    return hexOf (Sphincs.keccak (m := Id) π (messageDigestInput rho (pk.take valueBytes) (pk.drop valueBytes) message))
  | "wots" | "wots_sign" =>
    let pk ← sized "public_key" 36
    let P := pk.take valueBytes
    let l ← nat "layer"
    let t ← nat "tree"
    let e ← nat "leaf"
    let message ← sized "message" valueBytes
    guard (l < 3 && t < 2^28 && e < 2^topHeight)
    if kind == "wots" then
      let sig ← sized "signature" (4 + chainCount * valueBytes)
      return ((wotsPublicKeyFromSignature (m := Id) π P l t e message sig).map hexOf).getD "null"
    else
      let seed ← sized "seed" 32
      let limit ← nat "limit"
      guard (limit ≤ attemptLimit)
      return ((wotsSignWithLimit π P seed l t e message limit).map hexOf).getD "null"
  | "fors" =>
    let pk ← sized "public_key" 36
    let d ← sized "digest" 32
    let sig ← sized "opening" (forsTreeCount * (forsTreeHeight + 1) * valueBytes)
    let (index,leaves) := digestFields d
    let (tree,leaf) := position index 0
    return hexOf (forsPublicKeyFromSignature (m := Id) π (pk.take valueBytes) tree leaf leaves sig)
  | "path" =>
    let pk ← sized "public_key" 36
    let height ← nat "height"
    let pos ← nat "position"
    let node ← sized "node" valueBytes
    let path ← sized "path" (valueBytes * height)
    return hexOf (climb (m := Id) (treeNode (m := Id) π (pk.take valueBytes) topLayer 0)
      node pos (chunks path valueBytes))
  | _ => none
end Implementation.Compare

def main (args : List String) : IO UInt32 := do
  let [directory] := args | do
    IO.eprintln "usage: implementation-kat CORPUS_DIR"
    return 2
  SignatureKat.compareDirectory (System.FilePath.mk directory / "components")
    ["indices", "codeword", "digest", "wots", "wots_sign", "fors", "path"] Implementation.Compare.runCase

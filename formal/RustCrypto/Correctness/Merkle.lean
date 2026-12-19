module
public import LeanCrypto.Hash
public import RustCrypto.Tree.Build.Levels
public import RustCrypto.Tree.Build.Coverage
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.BuildRoot

theorem hash_length (P a x : Bytes) : (tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 P a x).length = 18 := by
  let hash : LeanCrypto.Hash 32 := ⟨keccak (m := Id) LeanVM.Semantics.keccakF1600, by
    intro input
    simp [keccak,Functor.map,LeanVM.Protocol.KeccakHash.digestBytes,
      LeanVM.Protocol.KeccakHash.wordBytes,List.length_flatMap]⟩
  exact hash.truncate_length (P ++ a ++ x) (by decide : 18 ≤ 32)

export LeanCrypto (fields_length)

theorem chunks_flatten (fields : List Bytes) (size : Nat) (hs : 0 < size)
    (hw : ∀ x ∈ fields, x.length = size) : Sphincs.chunks fields.flatten size = fields :=
  LeanCrypto.chunks_flatten fields size hs hw

/-- A leaf and its sibling at each level climb to their canonical Merkle ancestor. -/
theorem climb_path (leaf : Nat → Bytes) (parent : Nat → Nat → Bytes → Bytes) (index height : Nat) :
    climb (m := Id) parent (leaf index) index ((List.range height).map
      (fun z => merkleNode leaf parent z (siblingIndex index z))) =
      merkleNode leaf parent height (index/2^height) :=
  LeanCrypto.Merkle.climb_path leaf (· ++ ·) parent index height

end RustCrypto.CanonicalCorrectness

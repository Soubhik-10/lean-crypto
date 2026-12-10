module
public import RustCrypto.Fors.DigestBridge
public import RustCrypto.Fors.Batch.Bridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 200000
set_option maxRecDepth 8192

def openingAt (bytes : List U8) (offset : Nat) : Aeneas.Std.Array U8 198#usize :=
  Aeneas.Std.Array.from (List.ofFn (fun i : Fin 198 => bytes[offset+i.val]!)) (by simp only [List.length_ofFn]; rfl)

theorem openingAt_val (bytes : List U8) (offset : Nat) (hroom : offset+198 ≤ bytes.length) :
    (openingAt bytes offset).val = (bytes.drop offset).take 198 := by
  apply List.ext_getElem
  · simp only [openingAt,Aeneas.Std.Array.from_val,List.length_ofFn,List.length_take,List.length_drop]
    omega
  · intro i hi hother
    simp only [openingAt,Aeneas.Std.Array.from_val,List.getElem_ofFn,List.getElem_take,List.getElem_drop]
    rw [getElem!_pos bytes (offset+i) (by simp only [openingAt,Aeneas.Std.Array.from_val,List.length_ofFn] at hi; omega)]

theorem openingAt_drop (bytes : List U8) (offset inner : Nat) (hroom : offset+inner+198 ≤ bytes.length) :
    openingAt (bytes.drop offset) inner = openingAt bytes (offset+inner) := by
  apply Aeneas.Std.Array.ext
  rw [openingAt_val _ inner (by simp only [List.length_drop]; omega),openingAt_val _ (offset+inner) hroom,
    List.drop_drop]

@[irreducible] def recovered (bytes : List U8) (digest : Sphincs.MessageDigest)
    (seed : Node) (idx : Sphincs.Index) (tree : Sphincs.ForsTreeIndex) : Sphincs.Digest :=
  Sphincs.Verification.forsTreeRecover (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
    idx tree (Sphincs.digestForsLeaves digest tree) (ForsBatch.nativeOpening (openingAt bytes (198*tree.val)))

def recoveredRoots (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) :
    Vector Sphincs.Digest Sphincs.forsTreeCount := Vector.ofFn (recovered bytes digest seed idx)

def rootsBefore (bytes : List U8) (digest : Sphincs.MessageDigest) (seed : Node)
    (idx : Sphincs.Index) (count : Nat) : List UInt8 :=
  ((recoveredRoots bytes digest seed idx).toList.take count).flatMap (fun x : Sphincs.Digest => HashSig.littleEndianBytes 18 x)

end RustCrypto.ForsForest
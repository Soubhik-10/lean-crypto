module
public import Implementation.Algorithms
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

def leafIndex (digest : Aeneas.Std.Array U8 32#usize) (tree : Nat) : Nat :=
  ((Implementation.digestFields (AddressBridge.native digest).toList).2)[tree]!

@[irreducible] def recovered (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize)
    (seed : Node) (idx : Nat) (tree : Fin 16) : Sphincs.Bytes :=
  ForsBatch.recoverOpening (nativeNode seed)
    idx tree (leafIndex digest tree) (AddressBridge.native (openingAt bytes (198*tree.val))).toList

def recoveredRoots (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : Node) (idx : Nat) :
    Vector Sphincs.Bytes Sphincs.forsTreeCount := Vector.ofFn (recovered bytes digest seed idx)

def rootsBefore (bytes : List U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (idx : Nat) (count : Nat) : List UInt8 :=
  ((recoveredRoots bytes digest seed idx).toList.take count).flatMap id

end RustCrypto.ForsForest
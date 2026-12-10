module
public import RustCrypto.Fors.Climb
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.ForsBatch
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem native_read_node (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) (h : level < 11) :
    nativeNode (readNode opening level) = ((native opening).toList.drop (18*level)).take 18 := by
  rw [nativeNode, readNode_eq _ _ h, native_list, nodeAt_val, openingNode, native_list,
    List.map_take, List.map_drop]

/-- The release decoder reads all ten siblings in the same order as the source. -/
theorem nativeOpening_eq (opening : Aeneas.Std.Array U8 198#usize) :
    Sphincs.chunks ((native opening).toList.drop 18) 18 =
      (List.range 10).map (fun level => nativeNode (readNode opening (level+1))) := by
  have hlen : (native opening).toList.length = 198 := by simp [native]
  simp only [Sphincs.chunks, List.length_drop, hlen, Nat.reduceSub, Nat.reduceAdd, Nat.reduceDiv]
  apply List.map_congr_left
  intro i hi
  have hi' : i < 10 := by simpa using hi
  rw [native_read_node _ _ (by omega), List.drop_drop]
  congr 2
  omega

end RustCrypto.ForsBatch

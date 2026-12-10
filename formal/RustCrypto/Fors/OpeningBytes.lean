module
public import RustCrypto.Fors.Batch.Leaf
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.ForsBatch
open RustCrypto.AddressBridge RustCrypto.TweakableBridge

private theorem read_node_bits (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) (h : level < 11) :
    nativeNode (readNode opening level) =
      HashSig.ofLittleEndianBytes 18 (((native opening).toList.drop (18*level)).take 18) := by
  change HashSig.ofLittleEndianBytes 18 (native (readNode opening level)).toList = _
  rw [readNode_eq _ _ h, native_list, nodeAt_val, openingNode, native_list, List.map_take, List.map_drop]

/-- The release decoder and the production slice reads give the same secret and all ten siblings. -/
theorem nativeOpening_eq (opening : Aeneas.Std.Array U8 198#usize) :
    nativeOpening opening = Sphincs.ForsTreeOpening.ofBytes (native opening).toList := by
  unfold nativeOpening Sphincs.ForsTreeOpening.ofBytes
  congr 1
  · simpa only [Nat.mul_zero, List.drop_zero] using read_node_bits opening 0 (by decide)
  · funext i
    have hi : i.val < 10 := i.isLt
    rw [read_node_bits opening (i.val+1) (by omega)]
    simp only [Sphincs.digestsOfPayload, List.drop_drop]
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm (18*i.val) 18]

end RustCrypto.ForsBatch
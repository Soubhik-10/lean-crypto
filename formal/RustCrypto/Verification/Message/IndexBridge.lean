module
public import RustCrypto.Hash.AddressBridge
public import RustCrypto.Fors.Digest
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge

def rawTree (d : Aeneas.Std.Array U8 32#usize) : Nat :=
  (65536*d.val[20]!.val + 256*d.val[21]!.val + d.val[22]!.val) % 2^23

def rawLeaf (d : Aeneas.Std.Array U8 32#usize) : Nat := d.val[23]!.val % 32

/-- Three big-endian tree bytes and five leaf bits select the deployed 28-bit index. -/
theorem digest_index_native (d : Aeneas.Std.Array U8 32#usize) :
    (Implementation.digestFields (AddressBridge.native d).toList).1 = rawTree d * 32 + rawLeaf d := by
  let bs := (AddressBridge.native d).toList
  have len : bs.length = 32 := by simp [bs]
  have bytes : (bs.drop 20).take 3 = [bs[20],bs[21],bs[22]] := by
    rw [List.drop_eq_getElem_cons (show 20 < bs.length by omega),
      List.drop_eq_getElem_cons (show 21 < bs.length by omega),
      List.drop_eq_getElem_cons (show 22 < bs.length by omega)]
    rfl
  change Sphincs.toNat ((bs.drop 20).take 3) % 2^23 * 32 + (bs.getD 23 0).toNat % 32 = _
  rw [bytes]
  simp [bs, Sphincs.toNat, rawTree, rawLeaf, AddressBridge.native_list, List.getD_eq_getElem?_getD,
    getElem!_pos]
  omega

end RustCrypto.MessageHashBridge

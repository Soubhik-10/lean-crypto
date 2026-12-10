module
public import RustCrypto.Hash.Core
public import Statement.LeanSphincs
public import Common.Codec
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.AddressBridge

def native {n : Usize} (values : Aeneas.Std.Array U8 n) : Vector UInt8 n.val :=
  ⟨(values.val.map (fun b => UInt8.ofBitVec b.bv)).toArray, by simp⟩

@[simp] theorem native_list {n : Usize} (values : Aeneas.Std.Array U8 n) :
    (native values).toList = values.val.map (fun b => UInt8.ofBitVec b.bv) := by rfl

def asBits {n : Usize} (value : Aeneas.Std.Array U8 n) : BitVec (8*n.val) :=
  HashSig.ofLittleEndianBytes n.val (native value).toList

@[simp] theorem asBits_bytes {n : Usize} (value : Aeneas.Std.Array U8 n) :
    HashSig.littleEndianBytes n.val (asBits value) = (native value).toList :=
  HashSig.littleEndianBytes_ofLittleEndianBytes (by simp)

private theorem be32 (x : U32) :
    (native (core.num.U32.to_be_bytes x)).toList = HashSig.bigEndianBytes 4 x.bv := by
  simp [native, core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, HashSig.bigEndianBytes, List.ofFn_succ]
  repeat' constructor
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  all_goals norm_num1
  all_goals omega

private theorem be64 (x : U64) :
    (native (core.num.U64.to_be_bytes x)).toList = HashSig.bigEndianBytes 8 x.bv := by
  simp [native, core.num.U64.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, HashSig.bigEndianBytes, List.ofFn_succ]
  repeat' constructor
  all_goals apply BitVec.eq_of_toNat_eq
  all_goals simp only [BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, BitVec.extractLsb'_toNat, Nat.shiftRight_eq_div_pow]
  all_goals norm_num1
  all_goals omega

def headBytes (seed : Aeneas.Std.Array U8 18#usize) (layer : U32) (tree : U64)
    (tag pair word2 word3 : U32) : List U8 :=
  seed.val ++ [UScalar.cast .U8 layer] ++ (core.num.U64.to_be_bytes tree).val ++
    [UScalar.cast .U8 tag] ++ (core.num.U32.to_be_bytes pair).val ++
    (core.num.U32.to_be_bytes word2).val ++ (core.num.U32.to_be_bytes word3).val

@[simp] theorem head_length (seed : Aeneas.Std.Array U8 18#usize) (layer : U32) (tree : U64)
    (tag pair word2 word3 : U32) : (headBytes seed layer tree tag pair word2 word3).length = 40 := by
  simp [headBytes]

theorem canonical_prefix (seed : Aeneas.Std.Array U8 18#usize) (layer : U32) (tree : U64)
    (tag : Sphincs.AddressType) (pair word2 word3 : U32) :
    (headBytes seed layer tree (⟨BitVec.ofNat 32 tag.word⟩ : U32) pair word2 word3).map (fun b => UInt8.ofBitVec b.bv) =
      (native seed).toList ++ (Sphincs.Address.mk (layer.bv.setWidth 8) tree.bv tag pair.bv word2.bv word3.bv).toBytes := by
  simp only [headBytes, List.map_append, List.map_cons, List.map_nil, Sphincs.Address.toBytes]
  rw [← be64, ← be32, ← be32, ← be32]
  simp only [native_list, List.append_assoc]
  have one : HashSig.bigEndianBytes 1 (layer.bv.setWidth 8) = [UInt8.ofBitVec (UScalar.cast .U8 layer).bv] := by
    change [UInt8.ofBitVec ((layer.bv.setWidth 8).extractLsb' 0 8)] = _
    rw [BitVec.extractLsb'_eq_self]
    rfl
  rw [one]
  cases tag <;> rfl

end RustCrypto.AddressBridge

module
public import Aeneas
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

theorem be32 (x : U32) :
    (native (core.num.U32.to_be_bytes x)).toList = Sphincs.bigEndian 4 x.val := by
  have bound : x.bv.toNat < 4294967296 := x.bv.isLt
  simp [native, core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Sphincs.bigEndian, List.range_succ]
  repeat' constructor
  all_goals apply UInt8.toNat_inj.1
  all_goals simp only [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.val]
  all_goals norm_num1
  all_goals simp only [U32.bv] at *
  all_goals omega

theorem be64 (x : U64) :
    (native (core.num.U64.to_be_bytes x)).toList = Sphincs.bigEndian 8 x.val := by
  have bound : x.bv.toNat < 18446744073709551616 := x.bv.isLt
  simp [native, core.num.U64.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Sphincs.bigEndian, List.range_succ]
  repeat' constructor
  all_goals apply UInt8.toNat_inj.1
  all_goals simp only [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth, BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.val]
  all_goals norm_num1
  all_goals simp only [U64.bv] at *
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
    (tag pair word2 word3 : U32) :
    (headBytes seed layer tree tag pair word2 word3).map (fun b => UInt8.ofBitVec b.bv) =
      (native seed).toList ++ Sphincs.address layer.val tree.val tag.val pair.val word2.val word3.val := by
  have one (x : U32) : Sphincs.bigEndian 1 x.val = [UInt8.ofBitVec (UScalar.cast .U8 x).bv] := by
    simp [Sphincs.bigEndian, List.range_succ]
    rfl
  simp only [Sphincs.address, one, ←be32, ←be64, native_list, headBytes, List.map_append,
    List.map_cons, List.map_nil, List.append_assoc]

theorem bigEndian_mod (x width bound : Nat) (h : width ≤ bound) :
    Sphincs.bigEndian width (x % 256^bound) = Sphincs.bigEndian width x := by
  unfold Sphincs.bigEndian
  apply List.map_congr_left
  intro i hi
  have hi' : i < width := by simpa using hi
  have hp : (256:Nat)^bound = 256^i * (256^(bound-i-1)*256) := by
    calc
      _ = 256^(i+(bound-i-1+1)) := congrArg (fun k : Nat => 256^k) (by omega)
      _ = _ := by rw [Nat.pow_add, Nat.pow_succ]
  apply UInt8.toNat_inj.1
  change x % 256^bound / 256^i % 256 = x / 256^i % 256
  rw [hp, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (Nat.dvd_mul_left 256 _)]

end RustCrypto.AddressBridge

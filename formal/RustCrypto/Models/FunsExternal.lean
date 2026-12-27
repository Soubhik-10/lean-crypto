module
public import LeanSphincs.Types
public import RustCrypto.Models.Compat
public import RustCrypto.Common.Chunks
public import RustCrypto.Models.Parser
public import EthLib.Cryptography.Hash.Keccak
public import Init.Data.Vector.Lemmas
@[expose] public section
open Aeneas Aeneas.Std Result
open lean_sphincs

/-! Concrete standard-library and Alloy interface semantics. Observable formatting
uses the explicit standard-library model documented in formal/Runtime. -/
set_option linter.dupNamespace false in
/-- The current translation uses the byte implementation and arrays of bytes.
The external zeroize contract concerns the final value of the borrowed slot. -/
def zeroize.Zeroize.Blanket.zeroize {Z : Type _}
    (inst : zeroize.DefaultIsZeroes Z) (_ : Z) : Result Z :=
  inst.coredefaultDefaultInst.default

def Array.Insts.ZeroizeZeroize.zeroize {N : Usize} (_ : zeroize.Zeroize U8)
    (_ : Aeneas.Std.Array U8 N) : Result (Aeneas.Std.Array U8 N) :=
  .ok (Aeneas.Std.Array.repeat N 0#u8)

def core.bool.Bool.then_some {T : Type _} (b : Bool) (x : T) : Result (Option T) :=
  .ok (if b then some x else none)

def Shared0T.Insts.CoreConvertAsRef.as_ref {T U : Type _}
    (inst : core.convert.AsRef T U) (x : T) : Result U := inst.as_ref x

def Slice.Insts.CoreConvertAsRefSlice.as_ref {T : Type _} (x : Slice T) :
    Result (Slice T) := .ok x

def Shared0T.Insts.CoreFmtDisplay.fmt {T : Type _} (inst : core.fmt.Display T)
    (x : T) (f : core.fmt.Formatter) := inst.fmt x f

def core.slice.Slice.first_chunk {T : Type _} (n : Usize) (s : Slice T) :
    Result (Option (Aeneas.Std.Array T n)) :=
  if h : n.val ≤ s.val.length then .ok (some (RustParser.readPrefix n s h))
  else .ok none

def alloy_primitives.bits.fixed.FixedBytes.Insts.CoreCloneClone.clone {N : Usize}
    (x : lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) := Result.ok x

def alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index
    {I O : Type _} {N : Usize} (inst : core.ops.index.Index (Aeneas.Std.Array U8 N) I O)
    (x : lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) (i : I) := inst.index x i

def alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut
    {I O : Type _} {N : Usize} (inst : core.ops.index.IndexMut (Aeneas.Std.Array U8 N) I O)
    (x : lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) (i : I) := inst.index_mut x i

def alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref
    {N : Usize} (x : lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) :=
  Result.ok (Aeneas.Std.Array.to_slice x)

def alloy_primitives.bits.fixed.FixedBytes.ZERO (N : Usize) :
    Result (lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) :=
  .ok (Aeneas.Std.Array.repeat N 0#u8)

def alloy_primitives.bits.fixed.FixedBytes.new {N : Usize} (x : Aeneas.Std.Array U8 N) :=
  Result.ok x

def alloy_primitives.bits.fixed.FixedBytes.as_slice {N : Usize}
    (x : lean_sphincs.alloy_primitives.bits.fixed.FixedBytes N) :=
  Result.ok (Aeneas.Std.Array.to_slice x)

namespace RustCrypto

def bytes (xs : List U8) : ByteArray :=
  ⟨(xs.map fun x => UInt8.ofNat x.val).toArray⟩

def digest (xs : List U8) : Aeneas.Std.Array U8 32#usize :=
  Aeneas.Std.Array.from
    ((EthLib.Cryptography.Hash.Keccak.keccak256 (bytes xs)).toList.map fun x =>
      (⟨x.toNat, by have := x.toNat_lt; scalar_tac⟩ : U8)) (by simp [Vector.toList, EthLib.Cryptography.Hash.Keccak.DIGEST_LEN_256])

end RustCrypto

def alloy_primitives.utils.keccak256_uncached {T : Type _}
    (inst : core.convert.AsRef T (Slice U8)) (x : T) := do
  let data ← inst.as_ref x
  Result.ok (RustCrypto.digest data.val)

def alloy_primitives.utils.Keccak256.new : Result alloy_primitives.utils.Keccak256 := .ok []

def alloy_primitives.utils.Keccak256.update {T : Type _}
    (inst : core.convert.AsRef T (Slice U8))
    (state : alloy_primitives.utils.Keccak256) (x : T) := do
  let data ← inst.as_ref x
  Result.ok (state ++ data.val)

def alloy_primitives.utils.Keccak256.finalize (state : alloy_primitives.utils.Keccak256) :=
  Result.ok (RustCrypto.digest state)

def sha3.Shake256.Insts.CoreDefaultDefault.default : Result sha3.Shake256 := .ok []

def sha3.Shake256.Insts.DigestUpdate.update (state : sha3.Shake256) (data : Slice U8) :
    Result sha3.Shake256 :=
  .ok (Implementation.Shake256.update state (data.val.map fun b => UInt8.ofBitVec b.bv))

def sha3.Shake256.Insts.DigestExtendableOutputShake256Reader.finalize_xof (state : sha3.Shake256) :
    Result sha3.Shake256Reader :=
  .ok (Implementation.Shake256.finalize state)

def sha3.Shake256Reader.Insts.DigestXofReader.read (reader : sha3.Shake256Reader) (dst : Slice U8) :
    Result (sha3.Shake256Reader × Slice U8) :=
  let output := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 reader dst.length
  .ok (output.2, .from (output.1.map fun b => (⟨b.toBitVec⟩ : U8)) (by
    simp [output, Implementation.Shake256.read_length]))


-- Assembly also pulls in digest 0.10. Aeneas disambiguates the same 0.11 SHAKE methods.
abbrev sha3.Shake256.Insts.Digest_1Update.update := sha3.Shake256.Insts.DigestUpdate.update
abbrev sha3.Shake256.Insts.Digest_1ExtendableOutputShake256Reader.finalize_xof :=
  sha3.Shake256.Insts.DigestExtendableOutputShake256Reader.finalize_xof
abbrev sha3.Shake256Reader.Insts.Digest_1XofReader.read := sha3.Shake256Reader.Insts.DigestXofReader.read

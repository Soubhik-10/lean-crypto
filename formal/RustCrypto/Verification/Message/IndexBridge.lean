module
public import RustCrypto.Fors.DigestBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge

def rawTree (digest : Aeneas.Std.Array U8 39#usize) : Nat :=
  (65536*(digest.val[35]!).val+256*(digest.val[36]!).val+(digest.val[37]!).val)%262144

def rawLeaf (digest : Aeneas.Std.Array U8 39#usize) : Nat := (digest.val[38]!).val

/-- The last four digest bytes select the same hypertree and bottom leaf as the release. -/
theorem digest_index_native (d : Sphincs.MessageDigest) :
    (Sphincs.digestIndex d).val =
      rawTree (ForsDigest.digestBytes d)*256+rawLeaf (ForsDigest.digestBytes d) := by
  unfold rawTree rawLeaf
  simp only [ForsDigest.digest_byte d _ (by decide : 35 < 39),
    ForsDigest.digest_byte d _ (by decide : 36 < 39),
    ForsDigest.digest_byte d _ (by decide : 37 < 39),
    ForsDigest.digest_byte d _ (by decide : 38 < 39)]
  have hb : Sphincs.messageDigestByte d 38 < 256 := BitVec.isLt _
  simp [Sphincs.digestIndex, Sphincs.messageDigestBigEndian, Sphincs.forsMessageByteCount,
    Sphincs.treeIndexByteCount, Sphincs.leafIndexByteCount, List.range_succ, Nat.mod_eq_of_lt hb]
  omega

end RustCrypto.MessageHashBridge

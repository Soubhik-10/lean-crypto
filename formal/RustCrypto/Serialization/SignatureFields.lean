module

public import RustCrypto.Serialization.Parser
public import Statement.LeanSphincs
@[expose] public section
open Aeneas Aeneas.Std Result

namespace RustCrypto.Layout

def nativeBytes (xs : List U8) : List UInt8 := xs.map fun x => UInt8.ofBitVec x.bv

/-- Read a field from a translated Rust cursor at a given position in a reference signature. -/
theorem read_at (sig : Sphincs.Signature) (cursor : Slice U8) (offset : Nat) (n : Usize)
    (hcursor : nativeBytes cursor.val = sig.bytes.toList.drop offset)
    (h : offset + n.val ≤ Sphincs.signatureByteCount) :
    ∃ field rest, lean_sphincs.signature.Reader.take n cursor = .ok (some field, rest) ∧
      nativeBytes field.val = (sig.bytes.toList.drop offset).take n.val ∧
      nativeBytes rest.val = sig.bytes.toList.drop (offset + n.val) := by
  have hlen := congrArg List.length hcursor
  simp [nativeBytes] at hlen
  have hn : n.val ≤ cursor.val.length := by omega
  refine ⟨_, _, RustParser.take_success n cursor hn, ?_, ?_⟩
  · simpa [nativeBytes, RustParser.readPrefix] using congrArg (List.take n.val) hcursor
  · simpa [nativeBytes, RustParser.readSuffix] using congrArg (List.drop n.val) hcursor

/-- Complete beta.3 partition used by the byte verifier, including the 18-level top path. -/
theorem signature_fields (sig : Sphincs.Signature) :
    let b := sig.bytes.toList
    b.take 18 ++ ((b.drop 18).take 3168 ++ ((b.drop 3186).take 742 ++
      ((b.drop 3928).take 742 ++ (b.drop 4670).take 976))) = b := by
  dsimp only
  have h : (sig.bytes.toList.drop 4670).length ≤ 976 := by simp [show Sphincs.signatureByteCount = 5646 from rfl]
  rw [List.take_of_length_le h]
  rw [show sig.bytes.toList.drop 4670 = (sig.bytes.toList.drop 3928).drop 742 by rw [List.drop_drop],
    List.take_append_drop]
  rw [show sig.bytes.toList.drop 3928 = (sig.bytes.toList.drop 3186).drop 742 by rw [List.drop_drop],
    List.take_append_drop]
  rw [show sig.bytes.toList.drop 3186 = (sig.bytes.toList.drop 18).drop 3168 by rw [List.drop_drop],
    List.take_append_drop,List.take_append_drop]

end RustCrypto.Layout

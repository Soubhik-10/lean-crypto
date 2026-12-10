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

/-- Field offsets in the signature traversed by the Rust reader: randomizer, FORS openings,
then each layer's counter, chain values and authentication path. -/
theorem signature_fields (sig : Sphincs.Signature) :
    let field := fun offset width => (sig.bytes.toList.drop offset).take width
    let node := fun offset => HashSig.ofLittleEndianBytes 18 (field offset 18)
    sig.fields = ⟨node 0,
      fun tree => ⟨node (18 + 198 * tree.val), fun j => node (18 + 198 * tree.val + 18 * (j.val + 1))⟩,
      fun layer =>
        let start := 5562 + Sphincs.layerSignatureOffset layer
        ⟨Sphincs.ofBigEndianBytes 4 (field start 4), fun i => node (start + 4 + 18 * i.val),
          fun j => node (start + 4 + 18 * (72 + j.val))⟩⟩ := by
  simp only [Sphincs.Signature.fields, List.drop_zero]
  congr 1
  · funext tree
    have ht : tree.val < 28 := tree.isLt
    unfold Sphincs.ForsTreeOpening.ofBytes
    congr 1
    · apply congrArg (HashSig.ofLittleEndianBytes 18)
      simp only [List.drop_take, List.take_take, List.drop_drop]
      change (sig.bytes.toList.drop (18 + 198 * tree.val)).take (min 18 (min 198 (5544 - 198 * tree.val))) = _
      congr 1
      omega
    · funext j
      have hj : j.val < 10 := j.isLt
      apply congrArg (HashSig.ofLittleEndianBytes 18)
      simp only [List.drop_take, List.take_take, List.drop_drop]
      congr 2 <;>
        simp only [Sphincs.forsOpeningByteCount, Sphincs.forsTreeOpeningByteCount,
          Sphincs.forsTreeCount, Sphincs.forsTreeHeight] <;> omega
  · funext layer
    unfold Sphincs.LayerSignature.ofBytes
    congr 1
    · apply congrArg (Sphincs.ofBigEndianBytes 4)
      simp only [List.take_take, List.drop_drop]
      congr 1
      simp [Sphincs.layerSignatureByteCount,Sphincs.chainCount]
    · funext i
      have hi : i.val < 72 := i.isLt
      apply congrArg (HashSig.ofLittleEndianBytes 18)
      simp only [List.drop_take, List.take_take, List.drop_drop]
      congr 1
      simp only [Sphincs.layerSignatureByteCount, Sphincs.chainCount]
      omega
    · funext j
      have hj := j.isLt
      apply congrArg (HashSig.ofLittleEndianBytes 18)
      simp only [List.drop_take, List.take_take, List.drop_drop]
      congr 2 <;>
        simp only [Sphincs.forsOpeningByteCount, Sphincs.forsTreeOpeningByteCount, Sphincs.forsTreeCount,
          Sphincs.forsTreeHeight, Sphincs.layerSignatureByteCount, Sphincs.chainCount] <;> omega

end RustCrypto.Layout

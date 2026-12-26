module
public import Dsa.Native.SlhBatch

public import Dsa.Native.SlhEffects

@[expose] public section
namespace Dsa.Native.SlhDsaShake256f

theorem batch : Slh.Batch.Ordered RustSlh.SlhDsaShake256f :=
  Slh.Batch.ordered _ (by decide)

theorem parameters : RustSlh.SlhDsaShake256f = ⟨32, 17, 4, 35, 9⟩ := by decide

theorem core :
    RustSlh.signatureLen RustSlh.SlhDsaShake256f = 49856 ∧
    RustSlh.SlhDsaShake256f.Bounds ∧ Slh.Roundtrip RustSlh.SlhDsaShake256f :=
  ⟨by decide, by unfold SlhParams.Bounds; decide,
    Slh.parameter_roundtrip _ (by unfold SlhParams.Bounds; decide)⟩

theorem source : SlhWrapper.Source RustSlh.SlhDsaShake256f RustSlhApi.SlhDsaShake256f :=
  SlhWrapper.source ⟨core.2.1, by decide, by decide, by decide⟩ (by decide)

theorem prepared : SlhWrapper.Prepared RustSlh.SlhDsaShake256f 960 :=
  SlhWrapper.prepared (by decide)

theorem buffers : Slh.Effects.Contract RustSlh.SlhDsaShake256f :=
  Slh.Effects.contract _

theorem all_tree_bits (tree : LeanCrypto.Field 8) :
    Slh.index tree.toList RustSlh.SlhDsaShake256f.treeBits =
      LeanCrypto.BigEndian.decode tree.toList := by
  rw [Slh.index_low_bits _ _ (by decide)]
  apply Nat.mod_eq_of_lt
  have h := LeanCrypto.BigEndian.toNat_lt tree.toList
  rw [tree.length_toList] at h
  exact h

end Dsa.Native.SlhDsaShake256f

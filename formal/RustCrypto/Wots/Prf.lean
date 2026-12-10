module
public import RustCrypto.Wots.Source
public import RustCrypto.Hash.AddressBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain RustCrypto.AddressBridge
open Sphincs.KeyGenerationAndSigning (ExpandedKey)
set_option maxHeartbeats 90000

private theorem prf_prefix (address : Address) (pair : U32) :
    (prfAddress address pair).val.take 40 =
      address.val.take 27 ++ [5#u8] ++ (core.num.U32.to_be_bytes pair).val ++ List.replicate 8 0#u8 := by
  have hz : (core.num.U32.to_be_bytes 0#u32).val = List.replicate 4 0#u8 := by decide +kernel
  have hc : UScalar.cast .U8 5#u32 = 5#u8 := by decide +kernel
  simp [prfAddress, positioned, domain, List.set_eq_take_append_cons_drop, List.setSlice!,
    List.take_append, List.drop_append, List.append_assoc, List.take_of_length_le,
    List.drop_of_length_le, hc, hz]

/-- For a key's public seed and layer/tree prefix, secret i in the translated WOTS
public-leaf loop is chain i's starting value in the pinned statement. -/
theorem streamNode_otsSecrets (key : ExpandedKey) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (i : Sphincs.ChainIndex) (address : Address)
    (publicSeed : Node) (seed : Aeneas.Std.Array U8 32#usize)
    (hpublic : (native publicSeed).toList = HashSig.littleEndianBytes 18 key.publicSeed)
    (hseed : seed.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = publicSeed.val ++ [UScalar.cast .U8 (stepWord layer.val)] ++
      (core.num.U64.to_be_bytes (⟨BitVec.ofNat 64 tree.val⟩ : U64)).val) :
    let r := chainReader address seed (stepWord leaf.val)
    HashSig.ofLittleEndianBytes 18 ((streamNode {r with offset := 18 * i.val}).val.map
      (fun b => UInt8.ofBitVec b.bv)) =
      (Sphincs.KeyGenerationAndSigning.otsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key layer tree leaf) i := by
  let pair := stepWord leaf.val
  let t : U64 := ⟨BitVec.ofNat 64 tree.val⟩
  have hz : (core.num.U32.to_be_bytes 0#u32).val = List.replicate 4 0#u8 := by decide +kernel
  have hc : UScalar.cast .U8 (⟨BitVec.ofNat 32 Sphincs.AddressType.wotsPrf.word⟩ : U32) = 5#u8 :=
    by decide +kernel
  have haddr : (prfAddress address pair).val.take 40 =
      headBytes publicSeed (stepWord layer.val) t ⟨BitVec.ofNat 32 Sphincs.AddressType.wotsPrf.word⟩ pair 0#u32 0#u32 := by
    rw [prf_prefix, hframe]
    simp [headBytes, hz, hc, List.append_assoc, t]
  have hinput : (chainReader address seed pair).input =
      Sphincs.addressedHashInput key.publicSeed (Sphincs.keygenDomainFields (.oneTimeKey layer tree leaf))
        key.secretSeed.bytes.toList := by
    dsimp only [chainReader, Implementation.Shake256.finalize]
    rw [List.map_append, haddr, canonical_prefix publicSeed (stepWord layer.val) t .wotsPrf pair 0#u32 0#u32, hpublic, hseed]
    have hl : (stepWord layer.val).bv.setWidth 8 = BitVec.ofNat 8 layer.val := by
      apply BitVec.eq_of_toNat_eq
      change ((BitVec.ofNat 32 layer.val).setWidth 8).toNat = (BitVec.ofNat 8 layer.val).toNat
      simp only [BitVec.toNat_setWidth, BitVec.toNat_ofNat]
      omega
    simp only [hl, Sphincs.addressedHashInput, Sphincs.keygenDomainFields, Sphincs.keyAddress, Sphincs.makeAddress,
      List.append_assoc]
    rfl
  dsimp only
  rw [hinput]
  simpa only [streamNode, Aeneas.Std.Array.from_val, List.map_map, Function.comp_def,
    UInt8.ofBitVec_toBitVec, List.map_id_fun', id_eq, Implementation.Shake256.update,
    Implementation.Shake256.finalize, List.nil_append, Sphincs.addressedHashInput,
    Sphincs.KeyGenerationAndSigning.otsSecrets]
    using Implementation.Shake256.read_secret LeanVM.Semantics.keccakF1600 key
      (.oneTimeKey layer tree leaf) Sphincs.chainCount i

end RustCrypto.WotsSource

module
public import RustCrypto.Tree.Build.RootBridge
public import RustCrypto.Serialization.Writer
public import RustCrypto.Verification.Layer.Index
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open Sphincs.KeyGenerationAndSigning (ExpandedKey treeLevels levelNode)

def pathValue (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer)
    (z : Fin (Sphincs.layerHeight l)) : Sphincs.Digest :=
  levelNode (treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx)) z.val
    (((Sphincs.leafOfIndex l idx).val >>> z.val) ^^^ 1)

def rootValue (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer) : Sphincs.Digest :=
  levelNode (treeLevels (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx)) (Sphincs.layerHeight l) 0

theorem write_path_spec (path : Aeneas.Std.Array Node 10#usize) (out : Slice U8)
    (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer)
    (hlen : out.val.length = 18 * Sphincs.layerHeight l)
    (hp : (path.val.take (Sphincs.layerHeight l)).map nativeNode = List.ofFn (pathValue key idx l)) :
    lean_sphincs.signature.write_nodes out path ⦃ result =>
      result.val.map (fun b => UInt8.ofBitVec b.bv) = Sphincs.digestsPayload (pathValue key idx l) ⦄ := by
  have hh : Sphincs.layerHeight l ≤ 10 := by unfold Sphincs.layerHeight; split <;> decide
  apply WP.spec_mono (Writer.write_nodes_spec path out)
  intro result hr
  have hc : min (10#usize).val (out.val.length / 18) = Sphincs.layerHeight l := by
    change min 10 (out.val.length / 18) = _
    rw [hlen]; omega
  dsimp only at hr
  rw [hc, List.drop_eq_nil_iff.mpr (show out.val.length ≤ Sphincs.layerHeight l * 18 by omega), List.append_nil] at hr
  rw [hr, Sphincs.digestsPayload, ← hp]
  simp only [Writer.headBytes, List.map_flatMap]
  apply Eq.trans _ (List.flatMap_map nativeNode (HashSig.littleEndianBytes 18) _).symm
  apply List.flatMap_congr
  intro node _
  exact (asBits_bytes node).symm

end RustCrypto.FullSign

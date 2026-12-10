module
public import RustCrypto.Tree.Build.RootBridge
public import RustCrypto.Serialization.Writer
public import RustCrypto.Verification.Layer.Index
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
open RustCrypto.BuildRoot (treeLevels levelNode)

def pathValues (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3) : List Sphincs.Bytes :=
  let tree := (Sphincs.position idx l.val).1
  let leaf := (Sphincs.position idx l.val).2
  let height := Sphincs.layerHeights.getD l.val 0
  if l.val < Sphincs.topLayer then
    (List.range height).map fun z => levelNode (treeLevels key l.val tree height) z ((leaf/2^z) ^^^ 1)
  else
    (List.range key.keptHeight).map (fun z => levelNode key.kept z ((leaf/2^z) ^^^ 1)) ++ key.surrogates

def cachePaths (key : Sphincs.SigningKey) (idx : Nat) (cache : lean_sphincs.tree.TopTree) : Prop :=
  lean_sphincs.tree.TopTree.path cache (stepWord (Sphincs.position idx 2).2) ⦃ p =>
    p.val.map nativeNode = pathValues key idx 2 ⦄

def rootValue (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3) : Sphincs.Bytes :=
  let height := Sphincs.layerHeights.getD l.val 0
  levelNode (treeLevels key l.val (Sphincs.position idx l.val).1 height) height 0

theorem height_le (l : Fin 3) : Sphincs.layerHeights.getD l.val 0 ≤ 18 := by
  obtain ⟨n,hn⟩ := l
  interval_cases n <;> decide +revert

theorem write_path_spec (path : Aeneas.Std.Array Node 18#usize) (out : Slice U8)
    (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3)
    (hlen : out.val.length = 18 * Sphincs.layerHeights.getD l.val 0)
    (hp : (path.val.take (Sphincs.layerHeights.getD l.val 0)).map nativeNode = pathValues key idx l) :
    lean_sphincs.signature.write_nodes out path ⦃ result =>
      result.val.map (fun b => UInt8.ofBitVec b.bv) = (pathValues key idx l).flatten ⦄ := by
  apply WP.spec_mono (Writer.write_nodes_spec path out)
  intro result hr
  have hc : min (18#usize).val (out.val.length / 18) = Sphincs.layerHeights.getD l.val 0 := by
    change min 18 _ = _
    rw [hlen]
    have := height_le l
    omega
  dsimp only at hr
  rw [hc, List.drop_eq_nil_iff.mpr (show out.val.length ≤ Sphincs.layerHeights.getD l.val 0 * 18 by omega), List.append_nil] at hr
  rw [hr, ← hp]
  unfold Writer.headBytes
  rw [List.map_flatMap,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro v _
  exact (native_list v).symm

end RustCrypto.FullSign

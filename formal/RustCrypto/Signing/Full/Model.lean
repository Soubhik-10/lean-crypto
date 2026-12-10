module
public import RustCrypto.Signing.Full.Path
public import RustCrypto.Wots.Signing.Full
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSignFrom)

def stages : List Sphincs.Layer := [0, 1, 2]

def nativeResult : core.result.Result (Aeneas.Std.Array U8 9930#usize) lean_sphincs.signing.SignError → Except Nat (List UInt8)
  | .Ok bytes => .ok (native bytes).toList
  | .Err (.CounterExhausted layer) => .error layer.val

def cachePaths (key : ExpandedKey) (idx : Sphincs.Index) (cache : lean_sphincs.tree.TopTree) : Prop :=
  lean_sphincs.tree.TopTree.path cache (stepWord (Sphincs.leafOfIndex Sphincs.topLayer idx).val)
    ⦃ path => path.val.map nativeNode = List.ofFn (pathValue key idx Sphincs.topLayer) ⦄

def layerSignature (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer)
    (counter : Sphincs.EncodingCounter) (values : Sphincs.ChainIndex → Sphincs.Digest) : Sphincs.LayerSignature l :=
  ⟨counter, values, pathValue key idx l⟩

def runStages (key : ExpandedKey) (idx : Sphincs.Index) (limit : Nat) :
    List Sphincs.Layer → Sphincs.Digest → List UInt8 → Except Nat (List UInt8)
  | [], _, written => .ok written
  | l :: rest, msg, written =>
      match otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key l (Sphincs.treeOfIndex l idx)
          (Sphincs.leafOfIndex l idx) msg limit 0 with
      | none => .error l.val
      | some (counter,values) => runStages key idx limit rest (rootValue key idx l)
          (written ++ (layerSignature key idx l counter values).toBytes)

end RustCrypto.FullSign

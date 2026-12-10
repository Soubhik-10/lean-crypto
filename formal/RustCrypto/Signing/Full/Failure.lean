module
public import RustCrypto.Signing.Full.SelectPath
public import RustCrypto.Signing.Full.Buffer
public import RustCrypto.Signing.Full.Constants
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSignFrom)
set_option maxRecDepth 4096

theorem payload_length {n : Nat} (ds : Fin n → Sphincs.Digest) : (Sphincs.digestsPayload ds).length = n*18 := by
  have allLength (vs : List Sphincs.Digest) : (vs.flatMap (HashSig.littleEndianBytes 18)).length = vs.length*18 := by
    induction vs with
    | nil => rfl
    | cons x xs ih =>
      change ((HashSig.littleEndianBytes 18 x) ++ xs.flatMap (HashSig.littleEndianBytes 18)).length = (xs.length+1)*18
      rw [List.length_append,ih]
      simp [HashSig.littleEndianBytes,Nat.add_mul,Nat.add_comm]
  rw [Sphincs.digestsPayload, allLength, List.length_ofFn]

abbrev State := Address × U64 × Aeneas.Std.Array U8 9930#usize × Node × Usize × Usize
abbrev Signed := core.result.Result (Aeneas.Std.Array U8 9930#usize) lean_sphincs.signing.SignError

def success (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer) (seed : Node)
    (written : List UInt8) (c : Sphincs.EncodingCounter) (values : Sphincs.ChainIndex → Sphincs.Digest) (s : State) : Prop :=
  s.1.val.take 18 = seed.val ∧ s.2.1.val = (Sphincs.treeOfIndex l idx).val ∧
  (native s.2.2.1).toList.take (stageOffset (l.val+1)) = written ++ (layerSignature key idx l c values).toBytes ∧
  (l ≠ Sphincs.topLayer → nativeNode s.2.2.2.1 = rootValue key idx l) ∧
  s.2.2.2.2.1.val = stageOffset (l.val+1) ∧ s.2.2.2.2.2.val = l.val+1

def resultAt (key : ExpandedKey) (idx : Sphincs.Index) (l : Sphincs.Layer) (seed : Node) (written : List UInt8)
    (choice : Option (Sphincs.EncodingCounter × (Sphincs.ChainIndex → Sphincs.Digest))) :
    ControlFlow State Signed → Prop
  | .cont state => match choice with
    | none => False
    | some (c,values) => success key idx l seed written c values state
  | .done result => choice = none ∧ nativeResult result = .error l.val

end RustCrypto.FullSign

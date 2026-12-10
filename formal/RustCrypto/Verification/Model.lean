module
public import RustCrypto.Verification.Message.Full
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.AddressBridge RustCrypto.TweakableBridge
def publicKey (key : Aeneas.Std.Array U8 36#usize) : Sphincs.PublicKey := ⟨native key⟩

theorem public_fields (key : Aeneas.Std.Array U8 36#usize) :
    (publicKey key).bytes.toList.take 18 = (native (MessageHashBridge.keySeed key)).toList ∧
    (publicKey key).bytes.toList.drop 18 = (native (MessageHashBridge.keyRoot key)).toList := by
  simp [publicKey,MessageHashBridge.keySeed,MessageHashBridge.keyRoot,native_list,List.map_take,List.map_drop]

def signature (bytes : List U8) (size : bytes.length = 5646) : Sphincs.Signature :=
  ⟨⟨(bytes.map fun b => UInt8.ofBitVec b.bv).toArray, by
    rw [List.size_toArray, List.length_map, size]
    decide +kernel⟩⟩

def referenceRootWith (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (pk msg sig : Sphincs.Bytes) : Option Sphincs.Bytes := do
  let seed := pk.take 18
  let info := Sphincs.messageDigest (m := Id) π (sig.take 18) seed (pk.drop 18) msg
  let index := info.1
  let pos := Sphincs.position index 0
  let fors := Sphincs.forsPublicKeyFromSignature (m := Id) π seed pos.1 pos.2 info.2 ((sig.drop 18).take 3168)
  let layers := sig.drop 3186
  let m ← Sphincs.verifyLayer (m := Id) π seed index 0 fors (layers.take 742)
  let rest := layers.drop 742
  let m ← Sphincs.verifyLayer (m := Id) π seed index 1 m (rest.take 742)
  Sphincs.verifyLayer (m := Id) π seed index 2 m (rest.drop 742)

abbrev referenceRoot := referenceRootWith LeanVM.Semantics.keccakF1600

def expectedVerify (key message : Aeneas.Std.Array U8 36#usize) (bytes : List U8) : Bool :=
  Sphincs.verifyBytes (m := Id) LeanVM.Semantics.keccakF1600 (native key).toList (native message).toList
    (bytes.map fun b => UInt8.ofBitVec b.bv)

def ForsContract : Prop :=
  ∀ (address : WotsChain.Address) (reader : Slice U8) (digest : Aeneas.Std.Array U8 32#usize) (seed : WotsChain.Node)
    (idx : Nat), 3168 ≤ reader.val.length → ForsForest.instanceFrame address seed idx →
    lean_sphincs.fors.recover_fors address reader digest
      (WotsChain.stepWord (Sphincs.position idx 0).2) ⦃ out =>
      out.1.map nativeNode = some (ForsForest.canonicalRecover reader.val digest seed idx) ∧
      ForsForest.instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 3168 ⦄

def RootContract : Prop :=
  ∀ (key message : Aeneas.Std.Array U8 36#usize) (bytes : Slice U8), bytes.val.length = 5646 →
    lean_sphincs.verifier.recover_root key message bytes ⦃ out => out.map nativeNode =
      referenceRoot (native key).toList (native message).toList (bytes.val.map fun b => UInt8.ofBitVec b.bv) ⦄

attribute [local irreducible] Sphincs.messageDigest Sphincs.forsPublicKeyFromSignature Sphincs.verifyLayer

private theorem compare_layers (a : Option Sphincs.Bytes)
    (b c : Sphincs.Bytes → Option Sphincs.Bytes) (root : Sphincs.Bytes) :
    (match a with
      | some x => match b x with
        | some y => match c y with
          | some z => z == root
          | _ => false
        | _ => false
      | _ => false) =
      ((a.bind fun x => (b x).bind c).map (fun z => decide (z = root))).getD false := by
  cases a with
  | none => rfl
  | some x =>
    cases h : b x with
    | none => simp [h]
    | some y => cases h' : c y <;> simp [h,h',Bool.beq_eq_decide_eq]

theorem expected_verify_root (key message : Aeneas.Std.Array U8 36#usize) (bytes : List U8) (h : bytes.length = 5646) :
    expectedVerify key message bytes =
      ((referenceRoot (native key).toList (native message).toList (bytes.map fun b => UInt8.ofBitVec b.bv)).map
        (fun root => decide (root = (native key).toList.drop 18))).getD false := by
  unfold expectedVerify Sphincs.verifyBytes referenceRoot referenceRootWith
  simp only [Vector.length_toList,List.length_map,h]
  simp only [show Sphincs.valueBytes = 18 from rfl,show Sphincs.signatureByteCount = 5646 from rfl,
    show Sphincs.chainCount = 36 from rfl,show Sphincs.forsTreeCount = 16 from rfl,
    show Sphincs.forsTreeHeight = 10 from rfl]
  simp only [show (36#usize).val = 36 from rfl, Nat.reduceMul, Nat.reduceAdd, ne_eq, not_true_eq_false,
    false_or, ite_false, Bind.bind, Pure.pure]
  rw [← compare_layers]
  rfl

end RustCrypto.WholeVerifier

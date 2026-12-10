module
public import RustCrypto.Verification.Message.Full
public import RustCrypto.Fors.Primitives
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.AddressBridge RustCrypto.TweakableBridge
open Sphincs.Verification

def publicKey (key : Aeneas.Std.Array U8 36#usize) : Sphincs.PublicKey := ⟨native key⟩

def signature (bytes : List U8) (size : bytes.length = 9930) : Sphincs.Signature :=
  ⟨⟨(bytes.map fun b => UInt8.ofBitVec b.bv).toArray, by
    rw [List.size_toArray, List.length_map, size]
    decide +kernel⟩⟩

theorem public_fields (key : Aeneas.Std.Array U8 36#usize) :
    (publicKey key).fields = ⟨nativeNode (MessageHashBridge.keySeed key), nativeNode (MessageHashBridge.keyRoot key)⟩ := by
  simp only [publicKey, Sphincs.PublicKey.fields, nativeNode, asBits, native_list, MessageHashBridge.keySeed,
    MessageHashBridge.keyRoot, Aeneas.Std.Array.from_val, List.map_take, List.map_drop]
  rfl

def referenceRootWith (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (pk : Sphincs.PublicKeyFields) (message : HashSig.Message) (sig : Sphincs.SignatureFields) :
    Option Sphincs.Digest :=
  let digest := messageDigest (m := Id) π pk sig.randomizer message
  let index := Sphincs.digestIndex digest
  let fors := forsRecover (m := Id) π pk.publicSeed index (Sphincs.digestForsLeaves digest) sig.forsOpening
  verifyLayers (m := Id) π pk.publicSeed index sig Sphincs.layerCount fors

abbrev referenceRoot := referenceRootWith LeanVM.Semantics.keccakF1600

def expectedVerify (key message : Aeneas.Std.Array U8 36#usize) (bytes : List U8) : Bool :=
  if h : bytes.length = 9930 then
    Sphincs.verifyWithKeccak (publicKey key) (MessageHashBridge.asMessage message) (signature bytes h)
  else false

def ForsContract : Prop :=
  ∀ (address : WotsChain.Address) (reader : Slice U8) (digest : Sphincs.MessageDigest) (seed : WotsChain.Node)
    (idx : Sphincs.Index), 5544 ≤ reader.val.length → ForsForest.instanceFrame address seed idx →
    lean_sphincs.fors.recover_fors address reader (ForsDigest.digestBytes digest)
      (WotsChain.stepWord (Sphincs.leafOfIndex 0 idx).val) ⦃ out =>
      out.1.map nativeNode = some (ForsForest.canonicalRecover reader.val digest seed idx) ∧
      ForsForest.instanceFrame out.2.1 seed idx ∧ out.2.2.val = reader.val.drop 5544 ⦄

def RootContract : Prop :=
  ∀ (key message : Aeneas.Std.Array U8 36#usize) (bytes : Slice U8) (h : bytes.val.length = 9930),
    lean_sphincs.verifier.recover_root key message bytes ⦃ out => out.map nativeNode =
      referenceRoot (publicKey key).fields (MessageHashBridge.asMessage message) (signature bytes.val h).fields ⦄

attribute [local irreducible] Sphincs.Verification.messageDigest Sphincs.Verification.forsRecover Sphincs.Verification.verifyLayers

private theorem verify_fields_root (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (pk : Sphincs.PublicKeyFields) (message : HashSig.Message) (sig : Sphincs.SignatureFields) :
    Sphincs.Verification.verifyFields (m := Id) π pk message sig =
      ((referenceRootWith π pk message sig).map (fun root => decide (root = pk.root))).getD false := by
  cases hr : referenceRootWith π pk message sig with
  | none =>
    unfold referenceRootWith at hr
    simp only [Sphincs.Verification.verifyFields, Bind.bind, Pure.pure, hr, Option.map_none, Option.getD_none]
  | some root =>
    unfold referenceRootWith at hr
    simp only [Sphincs.Verification.verifyFields, Bind.bind, Pure.pure, hr, Option.map_some, Option.getD_some]

private theorem verify_packed_with (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState) (key : Sphincs.PublicKey) (message : HashSig.Message) (sig : Sphincs.Signature) :
    Id.run (Sphincs.Verification.verify (m := Id) π key message sig) =
      ((referenceRootWith π key.fields message sig.fields).map (fun root => decide (root = key.fields.root))).getD false :=
  verify_fields_root π key.fields message sig.fields

private theorem expected_verify_sized (key message : Aeneas.Std.Array U8 36#usize)
    (bytes : List U8) (h : bytes.length = 9930) :
    expectedVerify key message bytes =
      Sphincs.verifyWithKeccak (publicKey key) (MessageHashBridge.asMessage message) (signature bytes h) :=
  dite_eq_left h

theorem expected_verify_root (key message : Aeneas.Std.Array U8 36#usize) (bytes : List U8) (h : bytes.length = 9930) :
    expectedVerify key message bytes =
      ((referenceRoot (publicKey key).fields (MessageHashBridge.asMessage message) (signature bytes h).fields).map
        (fun root => decide (root = (publicKey key).fields.root))).getD false :=
  (expected_verify_sized key message bytes h).trans
    (verify_packed_with LeanVM.Semantics.keccakF1600 (publicKey key) (MessageHashBridge.asMessage message) (signature bytes h))

end RustCrypto.WholeVerifier

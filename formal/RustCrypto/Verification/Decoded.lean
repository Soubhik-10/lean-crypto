module
public import RustCrypto.Verification.Layer.Model
public import RustCrypto.Verification.Api
public import RustCrypto.Serialization.SignatureFields
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem packed_bytes (bytes : List U8) (h : bytes.length = 9930) :
    (signature bytes h).bytes.toList = bytes.map (fun b => UInt8.ofBitVec b.bv) := by
  simp [signature]

private theorem counter_native (bytes : List U8) (h : 4 ≤ bytes.length) :
    WotsRecover.nativeCounter bytes = Sphincs.ofBigEndianBytes 4 ((bytes.take 4).map (fun b => UInt8.ofBitVec b.bv)) := by
  let input := WotsRecover.counterBytes bytes
  let word := core.num.U32.from_be_bytes input
  have he := be32 word
  rw [show core.num.U32.to_be_bytes word = input from WotsRecover.counter_bytes_roundtrip input,
    native_list, show input.val = bytes.take 4 from WotsRecover.counterBytes_val bytes h] at he
  rw [he, Sphincs.ofBigEndianBytes]
  have hr : (HashSig.bigEndianBytes 4 word.bv).reverse = HashSig.littleEndianBytes 4 word.bv := by
    simp [HashSig.bigEndianBytes, HashSig.littleEndianBytes, List.ofFn_succ]
  rw [hr, HashSig.ofLittleEndianBytes_littleEndianBytes]
  rfl

private theorem fold_path_congr {m : Type → Type} [Monad m] (node : Nat → Nat → HashSig.HashInput → m Sphincs.Digest)
    (leaf : Nat) (a b : Nat → Sphincs.Digest) (n : Nat) (x : Sphincs.Digest) (h : ∀ i, i<n → a i = b i) :
    Sphincs.foldPath node leaf a n x = Sphincs.foldPath node leaf b n x := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [Sphincs.foldPath, ih (fun i hi => h i (by omega)), h n (by omega)]

theorem layer_root_decoded (sig : Sphincs.Signature) (layer : Sphincs.Layer) (bytes : List U8)
    (seed message : Node) (index : Sphincs.Index)
    (hbytes : bytes.map (fun b => UInt8.ofBitVec b.bv) = sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset layer))
    (hroom : 1300 ≤ bytes.length) :
    LayerInput.layerRoot bytes seed message layer index =
      (Sphincs.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer
        (Sphincs.treeOfIndex layer index) (Sphincs.leafOfIndex layer index) (asBits message)
        (sig.fields.layers layer).counter (sig.fields.layers layer).chainValues).map
        (Sphincs.Verification.treeFold (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer
          (Sphincs.treeOfIndex layer index) (Sphincs.leafOfIndex layer index) (Sphincs.Verification.layerPath sig.fields layer)
          (Sphincs.layerHeight layer)) := by
  have field (skip count : Nat) :
      ((bytes.drop skip).take count).map (fun b => UInt8.ofBitVec b.bv) =
        (sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset layer+skip)).take count := by
    rw [List.map_take, List.map_drop, hbytes, List.drop_drop]
  have hc : WotsRecover.nativeCounter bytes = (sig.fields.layers layer).counter := by
    rw [counter_native _ (by omega), Layout.signature_fields]
    exact congrArg (Sphincs.ofBigEndianBytes 4) (by simpa using field 0 4)
  have hd : Sphincs.digestsOfPayload 72 ((bytes.drop 4).map (fun b => UInt8.ofBitVec b.bv)) =
      (sig.fields.layers layer).chainValues := by
    funext i
    rw [Layout.signature_fields]
    apply congrArg (HashSig.ofLittleEndianBytes 18)
    simpa only [List.map_take, List.map_drop, List.drop_drop, Nat.add_assoc] using field (4+18*i.val) 18
  simp only [LayerInput.layerRoot, WotsRecover.expectedLeaf, ite_eq_left hroom, hc, hd]
  apply congrArg (fun f => Option.map f _)
  funext x
  apply fold_path_congr
  intro i hi
  rw [Sphincs.Verification.layerPath, dite_eq_left hi, Layout.signature_fields]
  apply congrArg (HashSig.ofLittleEndianBytes 18)
  simp only [List.map_take, List.map_drop, hbytes, List.drop_drop]
  congr 2
  omega


def layerStep (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (seed : Sphincs.PublicParameter) (index : Sphincs.Index) (sig : Sphincs.SignatureFields)
    (layer : Sphincs.Layer) (message : Sphincs.Digest) : Option Sphincs.Digest :=
  let tree := Sphincs.treeOfIndex layer index
  let leaf := Sphincs.leafOfIndex layer index
  (Sphincs.Verification.otsLeaf (m := Id) π seed layer tree leaf message (sig.layers layer).counter
    (sig.layers layer).chainValues).map (Sphincs.Verification.treeFold (m := Id) π seed layer tree leaf
      (Sphincs.Verification.layerPath sig layer) (Sphincs.layerHeight layer))

attribute [local irreducible] Sphincs.Verification.otsLeaf Sphincs.Verification.treeFold
set_option maxHeartbeats 600000

private theorem verify_layers_next (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (seed : Sphincs.PublicParameter) (index : Sphincs.Index) (sig : Sphincs.SignatureFields)
    (n : Nat) (msg : Sphincs.Digest) (h : n < Sphincs.layerCount) :
    Sphincs.Verification.verifyLayers (m := Id) π seed index sig (n+1) msg =
      (layerStep π seed index sig ⟨Sphincs.layerCount-1-n, by omega⟩ msg).bind
        (fun root => if n = 0 then some root else Sphincs.Verification.verifyLayers (m := Id) π seed index sig n root) := by
  let layer : Sphincs.Layer := ⟨Sphincs.layerCount-1-n, by omega⟩
  cases ho : Sphincs.Verification.otsLeaf (m := Id) π seed layer (Sphincs.treeOfIndex layer index)
      (Sphincs.leafOfIndex layer index) msg (sig.layers layer).counter (sig.layers layer).chainValues <;>
    dsimp only [layer] at ho <;>
    simp only [Sphincs.Verification.verifyLayers, dite_eq_left h, layerStep, Bind.bind, Pure.pure, ho] <;> rfl

theorem three_layers (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (seed : Sphincs.PublicParameter) (index : Sphincs.Index) (sig : Sphincs.SignatureFields) (msg : Sphincs.Digest) :
    Sphincs.Verification.verifyLayers (m := Id) π seed index sig Sphincs.layerCount msg =
      (layerStep π seed index sig 0 msg).bind (fun x => (layerStep π seed index sig 1 x).bind (layerStep π seed index sig 2)) := by
  change Sphincs.Verification.verifyLayers (m := Id) π seed index sig (2+1) msg = _
  rw [verify_layers_next π seed index sig 2 msg (by decide)]
  simp only [OfNat.ofNat_ne_zero, ite_false]
  apply congrArg (fun f => Option.bind _ f)
  funext x
  rw [verify_layers_next π seed index sig 1 x (by decide)]
  simp only [one_ne_zero, ite_false]
  apply congrArg (fun f => Option.bind _ f)
  funext y
  rw [verify_layers_next π seed index sig 0 y (by decide)]
  simp
  rfl

end RustCrypto.WholeVerifier

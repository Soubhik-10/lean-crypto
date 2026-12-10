module
public import RustCrypto.Wots.Recovery.Layout
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge

private theorem sequence_id {α : Type} {n : Nat} (f : Fin n → Id α) :
    HashSig.OverPermutation.sequenceFin f = f := by
  induction n with
  | zero => funext i; exact Fin.elim0 i
  | succ n ih =>
    funext i
    rw [HashSig.OverPermutation.sequenceFin]
    change (if h : i.val = 0 then f 0 else (HashSig.OverPermutation.sequenceFin
      (fun j : Fin n => f j.succ)) ⟨i.val-1,by omega⟩) = f i
    rw [ih]
    split <;> rename_i h
    · exact congrArg f (Fin.ext h.symm)
    · apply congrArg f
      apply Fin.ext
      change i.val - 1 + 1 = i.val
      omega

theorem canonical_leaf (bytes : List U8) (seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (message : Sphincs.Digest)
    (counter : Sphincs.EncodingCounter) :
    Sphincs.Verification.otsLeaf (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf message
      counter (Sphincs.digestsOfPayload 72 (bytes.map fun b => UInt8.ofBitVec b.bv)) =
      (Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
        message counter).map (fun word => Sphincs.Verification.leafHash (m := Id) LeanVM.Semantics.keccakF1600
          (asBits seed) layer tree leaf (endVector bytes word seed layer tree leaf)) := by
  unfold Sphincs.Verification.otsLeaf
  cases h : Sphincs.Verification.encode (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed) layer tree leaf
      message counter with
  | none => rfl
  | some word =>
    simp only [Bind.bind, Pure.pure, Option.map_some, sequence_id]
    rfl
end RustCrypto.WotsRecover

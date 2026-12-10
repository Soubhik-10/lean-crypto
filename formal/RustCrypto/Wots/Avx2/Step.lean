module
public import RustCrypto.Wots.Recovery.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge

def chainFrame (a : Address) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) :=
  a.val.take 32 = chainHead seed layer tree leaf

@[irreducible] def chainHash (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (chain step : Nat) (value : Sphincs.Digest) : Sphincs.Digest :=
  Sphincs.Verification.addressedHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
    (Sphincs.keyAddress .wotsHash layer tree leaf chain step) (HashSig.littleEndianBytes 18 value)

def progress (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (word : Sphincs.Encoding) (chain : Sphincs.ChainIndex) (value : Sphincs.Digest) : Nat → Sphincs.Digest
  | 0 => value
  | step+1 => if (word chain).val ≤ step then chainHash seed layer tree leaf chain.val step
      (progress seed layer tree leaf word chain value step) else progress seed layer tree leaf word chain value step

/-- The three masked rounds compute precisely the unspent part of each signed chain. -/
theorem progress_end (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (word : Sphincs.Encoding) (chain : Sphincs.ChainIndex) (value : Sphincs.Digest) :
    progress seed layer tree leaf word chain value 3 = Sphincs.Verification.recoverChain (m := Id)
      LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf chain (word chain) value := by
  have hd : (word chain).val < 4 := (word chain).isLt
  have hc : (word chain).val = 0 ∨ (word chain).val = 1 ∨ (word chain).val = 2 ∨ (word chain).val = 3 := by omega
  rcases hc with h|h|h|h
  all_goals simp only [progress, Sphincs.Verification.recoverChain, h,
    show HashSig.chainLength - 1 = 3 from rfl]
  all_goals unfold chainHash
  all_goals rfl
end RustCrypto.WotsAvx2

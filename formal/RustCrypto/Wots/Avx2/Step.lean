module
public import RustCrypto.Wots.Recovery.Model
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge

def chainFrame (a : Address) (seed : Node) (layer tree leaf : Nat) :=
  a.val.take 32 = chainHead seed layer tree leaf

def chainHash (seed : Node) (layer tree leaf chain step : Nat) (value : Sphincs.Bytes) : Sphincs.Bytes :=
  Sphincs.tweakableHash (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
    (Sphincs.address layer tree Sphincs.AddressType.chain leaf chain step) value

def progress (seed : Node) (layer tree leaf : Nat) (word : List Nat) (chain : Fin 36)
    (value : Sphincs.Bytes) (steps : Nat) : Sphincs.Bytes :=
  Implementation.scheduledEnd (fun v j => chainHash seed layer tree leaf chain.val j v)
    (word.getD chain.val 0) steps value

theorem progress_succ (seed : Node) (layer tree leaf : Nat) (word : List Nat) (chain : Fin 36)
    (value : Sphincs.Bytes) (step : Nat) :
    progress seed layer tree leaf word chain value (step+1) =
      let prev := progress seed layer tree leaf word chain value step
      if word.getD chain.val 0 ≤ step then chainHash seed layer tree leaf chain.val step prev else prev := by
  simp only [progress,Implementation.scheduledEnd,List.range_succ,List.foldl_append,List.foldl_cons,List.foldl_nil]

/-- Fifteen masked rounds compute precisely the unspent segment of each WOTS chain. -/
theorem progress_end (seed : Node) (layer tree leaf : Nat) (word : List Nat) (chain : Fin 36)
    (value : Sphincs.Bytes) :
    progress seed layer tree leaf word chain value 15 = Sphincs.chain (m := Id)
      LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf chain.val value (word.getD chain.val 0) 15 :=
  Implementation.scheduledEnds_eq_recoverChain LeanVM.Semantics.keccakF1600
    (nativeNode seed) layer tree leaf chain.val (word.getD chain.val 0) value

end RustCrypto.WotsAvx2

module
public import RustCrypto.Fors.Signing.Full
public import RustCrypto.Hash.ContextFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelForest
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib

abbrev Trees := Aeneas.Std.Array (Node × Aeneas.Std.Array U8 176#usize) 24#usize

def InputsCorrect (trees : Trees) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (idx : Nat) (digest : Aeneas.Std.Array U8 34#usize) : Prop :=
  ∀ kappa : Fin 24,
    nativeNode (trees[kappa.val]!).1 = (ForsSigning.opening seed secret idx digest kappa).2 ∧
    ForsSigning.asBytes (trees[kappa.val]!).2.val =
      (EthLib.Cryptography.Sphincs.treeOpeningBytes (ForsSigning.opening seed secret idx digest kappa).1).toList

def invariant (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (idx : Nat)
    (digest : Aeneas.Std.Array U8 34#usize) (original : Aeneas.Std.Array U8 4224#usize)
    (initialRoots : List U8) (state : List U8 × Aeneas.Std.Array U8 4224#usize × Usize) : Prop :=
  state.2.2.val ≤ 24 ∧
  ForsSigning.asBytes state.2.1.val = ForsSigning.encodedPrefix seed secret idx digest state.2.2.val ++
    (ForsSigning.asBytes original.val).drop (176*state.2.2.val) ∧
  ForsSigning.asBytes state.1 = ForsSigning.asBytes initialRoots ++
    ForsSigning.rootsPrefix seed secret idx digest state.2.2.val

end RustCrypto.ParallelForest

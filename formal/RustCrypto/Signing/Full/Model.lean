module
public import Implementation.Algorithms
public import RustCrypto.Hash.AddressBridge
public import LeanSphincs.Funs
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open Sphincs RustCrypto.AddressBridge
local notation "π" => LeanVM.Semantics.keccakF1600

inductive Failure where
  | randomizer
  | counter (layer : Nat)
deriving DecidableEq

def nativeResult : core.result.Result (Aeneas.Std.Array U8 5646#usize) lean_sphincs.signing.SignError → Except Failure Bytes
  | .Ok bytes => .ok (native bytes).toList
  | .Err .RandomizerExhausted => .error .randomizer
  | .Err (.CounterExhausted layer) => .error (.counter layer.val)

/-- The release constructs the authentication path only after finding the WOTS counter. -/
def layerWithLimit (key : SigningKey) (idx layer : Nat) (message : Bytes) (limit : Nat) : Option (Bytes × Bytes) := do
  let (tree, leaf) := position idx layer
  let wots ← Implementation.wotsSignWithLimit π key.publicSeed key.seed layer tree leaf message limit
  if layer < topLayer then
    let height := layerHeights.getD layer 0
    let leaves := (List.range (2^height)).mapM (m := Id) fun j =>
      wotsPublicKey (m := Id) π key.publicSeed key.seed layer tree j
    let levels := merkleLevels (m := Id) (treeNode π key.publicSeed layer tree) height leaves
    let path := (List.range height).map fun z => (levels.getD z []).getD ((leaf / 2^z).xor 1) []
    return (wots ++ path.flatten,(levels.getD height []).getD 0 [])
  else
    let path := (List.range key.keptHeight).map fun z => (key.kept.getD z []).getD ((leaf / 2^z).xor 1) []
    return (wots ++ path.flatten ++ key.surrogates.flatten,key.root)

theorem release_layer (key : SigningKey) (idx layer : Nat) (msg : Bytes) :
    layerWithLimit key idx layer msg attemptLimit = signLayer (m := Id) π key idx layer msg := by
  unfold layerWithLimit signLayer
  simp only [Implementation.wotsSignWithLimit_default,Bind.bind,Pure.pure]
  cases wotsSign (m := Id) π key.publicSeed key.seed layer (position idx layer).1 (position idx layer).2 msg with
  | none => rfl
  | some bytes => rfl

def runStages (key : SigningKey) (idx limit : Nat) : List Nat → Bytes → Bytes → Except Failure Bytes
  | [], _, written => .ok written
  | layer :: layers, node, written => do
    let some (sig,next) := layerWithLimit key idx layer node limit | throw (.counter layer)
    runStages key idx limit layers next (written ++ sig)

theorem runStages_three (key : SigningKey) (idx limit : Nat) (node written : Bytes) :
    runStages key idx limit [0,1,2] node written = (do
      let some (a,n0) := layerWithLimit key idx 0 node limit | throw (.counter 0)
      let some (b,n1) := layerWithLimit key idx 1 n0 limit | throw (.counter 1)
      let some (c,_) := layerWithLimit key idx 2 n1 limit | throw (.counter 2)
      return written ++ a ++ b ++ c) := by
  cases h : layerWithLimit key idx 0 node limit with
  | none => simp [runStages,h]
  | some a =>
    rcases a with ⟨a,n0⟩
    cases h1 : layerWithLimit key idx 1 n0 limit with
    | none => simp [runStages,h,h1]
    | some b =>
      rcases b with ⟨b,n1⟩
      cases h2 : layerWithLimit key idx 2 n1 limit <;> simp [runStages,h,h1,h2,List.append_assoc,Pure.pure,Except.pure]

def signFromKey (key : SigningKey) (message : HashSig.Message) (limit : Nat) : Except Failure Bytes := do
  let raw := message.bytes.toList
  let initial := (keccak (m := Id) π (key.prfKey ++ key.publicSeed ++ messageFrame ++ raw)).take valueBytes
  let some (rho,idx,indices) := randomizer (m := Id) π key raw limit (toNat initial) | throw .randomizer
  let (tree,leaf) := position idx 0
  let (node,fors) := forsSign (m := Id) π key.publicSeed key.seed tree leaf indices
  let some (a,n0) := layerWithLimit key idx 0 node limit | throw (.counter 0)
  let some (b,n1) := layerWithLimit key idx 1 n0 limit | throw (.counter 1)
  let some (c,_) := layerWithLimit key idx 2 n1 limit | throw (.counter 2)
  return rho ++ fors ++ a ++ b ++ c

def signBounded (secret : Sphincs.SecretKey) (message : HashSig.Message) (limit : Nat) : Except Failure Bytes :=
  signFromKey (Sphincs.keygen (m := Id) π secret).2 message limit

attribute [local irreducible] Sphincs.randomizer Sphincs.forsSign Sphincs.signLayer Sphincs.keccak Sphincs.position

set_option maxHeartbeats 2000000 in
theorem default_release (key : SigningKey) (message : HashSig.Message) :
    (signFromKey key message attemptLimit).toOption = Sphincs.signBytes (m := Id) π key message.bytes.toList := by
  unfold signFromKey Sphincs.signBytes
  simp only [Vector.length_toList,ne_eq,not_true_eq_false,ite_false,release_layer,Bind.bind,Pure.pure]
  let raw := message.bytes.toList
  let initial := (keccak (m := Id) π (key.prfKey ++ key.publicSeed ++ messageFrame ++ raw)).take valueBytes
  cases hr : randomizer (m := Id) π key raw attemptLimit (toNat initial) with
  | none => rfl
  | some found =>
    obtain ⟨rho,idx,indices⟩ := found
    dsimp only
    cases hf : forsSign (m := Id) π key.publicSeed key.seed (position idx 0).1 (position idx 0).2 indices with
    | mk node fors =>
      dsimp only
      cases h0 : signLayer (m := Id) π key idx 0 node with
      | none => rfl
      | some p =>
        obtain ⟨s0,n0⟩ := p
        dsimp only
        cases h1 : signLayer (m := Id) π key idx 1 n0 with
        | none => rfl
        | some p =>
          obtain ⟨s1,n1⟩ := p
          dsimp only
          cases h2 : signLayer (m := Id) π key idx 2 n1 <;> rfl

end RustCrypto.FullSign

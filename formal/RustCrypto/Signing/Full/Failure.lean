module
public import RustCrypto.Signing.Full.SelectPath
public import RustCrypto.Signing.Full.Buffer
public import RustCrypto.Signing.Full.Constants
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge
local notation "π" => LeanVM.Semantics.keccakF1600

abbrev State := Address × U64 × Aeneas.Std.Array U8 5646#usize × Node × Usize × Usize
abbrev Signed := core.result.Result (Aeneas.Std.Array U8 5646#usize) lean_sphincs.signing.SignError

def choice (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3) (msg : Sphincs.Bytes) (limit : Nat) :=
  Implementation.wotsSignWithLimit π key.publicSeed key.seed l.val (Sphincs.position idx l.val).1
    (Sphincs.position idx l.val).2 msg limit

theorem layer_choice (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3) (msg : Sphincs.Bytes) (limit : Nat) :
    layerWithLimit key idx l.val msg limit = (choice key idx l msg limit).map (fun bytes =>
      (bytes ++ (pathValues key idx l).flatten, if l.val = 2 then key.root else rootValue key idx l)) := by
  unfold layerWithLimit
  change ((choice key idx l msg limit).bind _) = _
  cases h : choice key idx l msg limit with
  | none => rfl
  | some bytes =>
    by_cases ht : l.val = 2
    · simp [ht,Sphincs.topLayer,Sphincs.position,pathValues,BuildRoot.levelNode,List.append_assoc]
    · have hl : l.val < Sphincs.topLayer := by change l.val < 2; have := l.isLt; omega
      simp [ht,hl,Sphincs.position,pathValues,rootValue,BuildRoot.treeLevels,BuildRoot.levelNode,BuildRoot.mapM_id]

def resultAt (key : Sphincs.SigningKey) (idx : Nat) (l : Fin 3) (seed : Node) (written : List UInt8)
    (wots : Option Sphincs.Bytes) : ControlFlow State Signed → Prop
  | .cont s => match wots with
    | none => False
    | some sig => s.1.val.take 18 = seed.val ∧ s.2.1.val = (Sphincs.position idx l.val).1 ∧
      (native s.2.2.1).toList.take (stageOffset (l.val+1)) = written ++ (sig ++ (pathValues key idx l).flatten) ∧
      (l.val ≠ 2 → nativeNode s.2.2.2.1 = rootValue key idx l) ∧
      s.2.2.2.2.1.val = stageOffset (l.val+1) ∧ s.2.2.2.2.2.val = l.val+1
  | .done result => wots = none ∧ nativeResult result = .error (.counter l.val)

end RustCrypto.FullSign

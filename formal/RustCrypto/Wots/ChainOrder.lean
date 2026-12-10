module
public import RustCrypto.Wots.Chain
@[expose] public section
open Aeneas Aeneas.Std
namespace RustCrypto.WotsChain

theorem walk_snoc (fuel start : Nat) (chain : U32) (address : Address) (node : Node) :
    walk (fuel+1) start chain address node =
      let prior := walk fuel start chain address node
      nodeStep prior.2 chain (start+fuel) prior.1 := by
  induction fuel generalizing start address node with
  | zero => simp [walk]
  | succ n ih =>
    let next := nodeStep address chain start node
    change walk (n+1) (start+1) chain next.2 next.1 =
      nodeStep (walk n (start+1) chain next.2 next.1).2 chain (start+(n+1))
        (walk n (start+1) chain next.2 next.1).1
    rw [ih]
    simp only [Nat.add_right_comm start 1 n, Nat.add_assoc]

end RustCrypto.WotsChain

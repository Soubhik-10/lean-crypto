module
public import RustCrypto.Tree.Climb
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ForsBatch
open RustCrypto.WotsChain

def openingNode (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) : List U8 :=
  (opening.val.drop (18*level)).take 18


def nodeAt (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) (hlevel : level < 11) : Node :=
  Aeneas.Std.Array.from (openingNode opening level) (by
    change (openingNode opening level).length = 18
    simp only [openingNode,List.length_take,List.length_drop]
    have hl : opening.val.length = 198 := by scalar_tac
    rw [hl]
    omega)

@[simp] theorem nodeAt_val (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) (hlevel : level < 11) :
    (nodeAt opening level hlevel).val = openingNode opening level := by
  simp only [nodeAt,Aeneas.Std.Array.from_val]


def readNode (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) : Node :=
  if hlevel : level < 11 then nodeAt opening level hlevel
  else Aeneas.Std.Array.from (List.replicate 18 0#u8) (by simp)

theorem readNode_eq (opening : Aeneas.Std.Array U8 198#usize) (level : Nat) (hlevel : level < 11) :
    readNode opening level = nodeAt opening level hlevel := by
  simp only [readNode,dite_eq_left hlevel]

def walk (opening : Aeneas.Std.Array U8 198#usize) :
    (fuel level : Nat) → U32 → Node → Address → Node × Address
  | 0,_,_,node,address => (node,address)
  | fuel+1,level,position,node,address =>
      let parent := RustCrypto.Climb.halfPosition position
      let step := RustCrypto.Climb.parentStep (positioned address (stepWord (level+1)) parent)
        position node (readNode opening (level+1))
      walk opening fuel (level+1) parent step.1 step.2


def leafStep (address : Address) (opening : Aeneas.Std.Array U8 198#usize) (position : U32) : Node × Address :=
  let current := positioned address 0#u32 position
  let secret := readNode opening 0
  (Aeneas.Std.Array.from ((RustCrypto.digest (current.val.take 40 ++ secret.val)).val.take 18) (by simp),
    current.setSlice! 40 secret.val)

end RustCrypto.ForsBatch

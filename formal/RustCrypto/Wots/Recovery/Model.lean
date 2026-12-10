module
public import RustCrypto.Wots.Ethlib
public import RustCrypto.Serialization.Parser
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

abbrev Digits := Aeneas.Std.Array U8 36#usize

def digitRelation (digits : Digits) (word : List Nat) : Prop :=
  ∀ i : Fin 36, (digits[i.val]!).val = word.getD i.val 0

def endVector (bytes : List U8) (word : List Nat) (seed : Node)
    (layer tree leaf : Nat) (i : Fin 36) : Sphincs.Bytes :=
  Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf i.val
    (((bytes.drop (18*i.val)).take 18).map (fun b => UInt8.ofBitVec b.bv)) (word.getD i.val 0) 15

def endsBefore (ends : Fin 36 → Sphincs.Bytes) (count : Nat) : Sphincs.Bytes :=
  ((List.ofFn ends).take count).flatten

theorem ends_before_succ (ends : Fin 36 → Sphincs.Bytes) (i : Fin 36) :
    endsBefore ends (i.val+1) = endsBefore ends i.val ++ ends i := by
  have hbound : i.val < (List.ofFn ends).length := by simp
  rw [endsBefore,endsBefore,List.take_succ_eq_append_getElem hbound,List.flatten_append,List.getElem_ofFn]
  simp

theorem ends_full (ends : Fin 36 → Sphincs.Bytes) : endsBefore ends 36 = (List.ofFn ends).flatten := by
  rw [endsBefore,List.take_of_length_le (by rw [List.length_ofFn])]

@[step] theorem walk_end_spec (address : Address) (seed : Node) (layer tree leaf : Nat) (chain : Fin 36)
    (start : U8) (value : Node) (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    lean_sphincs.wots.walk_chain address (stepWord chain.val) start 15#u8 value ⦃ out =>
      nativeNode out.1 = Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        layer tree leaf chain.val (nativeNode value) start.val 15 ∧ out.2.val.take 32 = address.val.take 32 ⦄ := by
  apply WP.spec_mono (walk_chain_spec address (stepWord chain.val) start 15#u8 value)
  rintro _ rfl
  have hw := walk_statement seed layer tree leaf chain.val address value start.val (15-start.val) hhead
  simpa only [Sphincs.chain,Nat.add_sub_cancel_left,show (15#u8).val = 15 from rfl] using hw

end RustCrypto.WotsRecover

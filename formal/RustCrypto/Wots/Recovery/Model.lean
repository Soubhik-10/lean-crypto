module
public import RustCrypto.Wots.Ethlib
public import RustCrypto.Serialization.Parser
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib

abbrev Digits := Aeneas.Std.Array U8 72#usize

def digitRelation (digits : Digits) (word : Sphincs.Encoding) : Prop :=
  ∀ i : Sphincs.ChainIndex, (digits[i.val]!).val = (word i).val

def endVector (bytes : List U8) (word : Sphincs.Encoding) (seed : Node)
    (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) :
    Sphincs.ChainIndex → Sphincs.Digest :=
  fun i => Sphincs.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
    layer tree leaf i (word i) (Sphincs.digestsOfPayload 72 (bytes.map (fun b => UInt8.ofBitVec b.bv)) i)

def endsBefore (ends : Sphincs.ChainIndex → Sphincs.Digest) (count : Nat) : List UInt8 :=
  ((List.ofFn ends).take count).flatMap (HashSig.littleEndianBytes 18)

theorem ends_before_succ (ends : Sphincs.ChainIndex → Sphincs.Digest) (i : Sphincs.ChainIndex) :
    endsBefore ends (i.val+1) = endsBefore ends i.val ++ HashSig.littleEndianBytes 18 (ends i) := by
  have hbound : i.val < (List.ofFn ends).length := by simp
  unfold endsBefore
  rw [List.take_succ_eq_append_getElem hbound]
  erw [List.flatMap_append]
  simp
  exact List.append_nil _

theorem ends_full (ends : Sphincs.ChainIndex → Sphincs.Digest) :
    endsBefore ends 72 = Sphincs.digestsPayload ends := by
  rw [endsBefore, List.take_of_length_le (by rw [List.length_ofFn]; exact Nat.le_refl _)]
  rfl

@[step] theorem walk_end_spec (address : Address) (seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (chain : Sphincs.ChainIndex)
    (start : U8) (digit : HashSig.WinternitzDigit) (value : Node) (hstart : start.val = digit.val)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    lean_sphincs.wots.walk_chain address (stepWord chain.val) start 3#u8 value ⦃ out =>
      asBits out.1 = Sphincs.Verification.recoverChain (m := Id) LeanVM.Semantics.keccakF1600
        (asBits seed) layer tree leaf chain digit (asBits value) ∧ out.2.val.take 32 = address.val.take 32 ⦄ := by
  apply WP.spec_mono (walk_chain_spec address (stepWord chain.val) start 3#u8 value)
  rintro _ rfl
  have hd : digit.val < 4 := digit.isLt
  simpa only [show (3#u8).val = 3 from rfl, hstart, Sphincs.Verification.recoverChain, show HashSig.chainLength - 1 = 3 from rfl] using
    walk_statement seed layer tree leaf chain address value start.val (3-start.val) (by omega) hhead
end RustCrypto.WotsRecover

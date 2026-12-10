module
public import RustCrypto.Wots.Signing.Source
public import RustCrypto.Wots.PublicLeafBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.AddressBridge RustCrypto.WotsChain
open Sphincs (Layer TreeIndex TreeLeafIndex ChainIndex)
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSecrets)
open Sphincs.Verification (chainWalk)

theorem overwrite_layout {α : Type} (output node : List α) (offset : Nat)
    (hnode : node.length = 18) (hroom : offset+18 ≤ output.length) :
    output.setSlice! offset node = output.take offset ++ node ++ output.drop (offset+18) := by
  have hm : min node.length (output.length-offset) = 18 := by omega
  simp only [List.setSlice!,hm]
  have ht : node.take 18 = node := List.take_of_length_le (by omega)
  rw [ht]

theorem overwrite_take {α : Type} (output node : List α) (offset : Nat)
    (hnode : node.length = 18) (hroom : offset+18 ≤ output.length) :
    (output.setSlice! offset node).take (offset+18) = output.take offset ++ node := by
  rw [overwrite_layout output node offset hnode hroom]
  have hp : offset ≤ output.length := by omega
  simp [List.take_append, List.take_of_length_le, hnode, Nat.min_eq_left hp]

theorem overwrite_drop {α : Type} (output node : List α) (offset extra : Nat)
    (hnode : node.length = 18) (hroom : offset+18 ≤ output.length) :
    (output.setSlice! offset node).drop (offset+18+extra) = output.drop (offset+18+extra) := by
  rw [overwrite_layout output node offset hnode hroom]
  have hp : offset ≤ output.length := by omega
  simp [List.drop_append, hnode, Nat.min_eq_left hp, List.drop_drop,
    Nat.add_comm, Nat.add_left_comm]

def signedNode (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (code : Sphincs.Encoding) (i : ChainIndex) :=
  chainWalk (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree leaf i 0 (code i).val
    ((otsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key layer tree leaf) i)

/-- The compiled signer overwrites just the requested chain slots with the statement's digests. -/
theorem sign_collect_statement (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (initial : Address) (digits : WotsSignSource.Digits)
    (code : Sphincs.Encoding) (hpk : asBits seed = key.publicSeed)
    (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : initial.val.take 27 = treePrefix seed layer tree)
    (hdigit : ∀ i : ChainIndex, digits[i.val]!.val = (code i).val) (fuel : Nat) :
    ∀ (start : Nat) (address : Address) (output : List U8), start+fuel ≤ 72 → 1300 ≤ output.length →
      address.val.take 32 = chainHead seed layer tree leaf →
      let r := WotsSource.chainReader initial secret (stepWord leaf.val)
      let out := WotsSignSource.signCollect digits fuel start address output {r with offset := 18*start}
      out.2.map (fun b => UInt8.ofBitVec b.bv) = (output.map (fun b => UInt8.ofBitVec b.bv)).take (4+start*18) ++
        endBytes (signedNode key layer tree leaf code) start fuel ++
        (output.map (fun b => UInt8.ofBitVec b.bv)).drop (4+(start+fuel)*18) ∧
        out.1.val.take 32 = address.val.take 32 := by
  induction fuel with
  | zero =>
    intro start address output _ _ _
    have he : endBytes (signedNode key layer tree leaf code) start 0 = [] := by
      unfold endBytes
      rw [List.take_zero]
      rfl
    simp [WotsSignSource.signCollect, he, List.take_append_drop]
  | succ n ih =>
    intro start address output hbound hout hhead
    have hi : start < Sphincs.chainCount := by change start < 72; omega
    let i : ChainIndex := ⟨start, hi⟩
    let reader := WotsSource.chainReader initial secret (stepWord leaf.val)
    let cur := {reader with offset := 18*start}
    let next := WotsSignSource.signStep address cur digits start
    have hp : (native seed).toList = HashSig.littleEndianBytes 18 key.publicSeed := by
      rw [← hpk]
      exact (asBits_bytes seed).symm
    have hsecret := WotsSource.streamNode_otsSecrets key layer tree leaf i initial seed secret hp hsk hframe
    change asBits (WotsSource.streamNode cur) = _ at hsecret
    have hd : digits[start]!.val = (code i).val := hdigit i
    have hb : 0 + digits[start]!.val ≤ 3 := by
      rw [hd]; have h : (code i).val < 4 := (code i).isLt; omega
    obtain ⟨hw, hsame⟩ := walk_statement seed layer tree leaf i address (WotsSource.streamNode cur) 0 _ hb hhead
    change asBits next.1 = _ at hw
    change next.2.val.take 32 = address.val.take 32 at hsame
    have hv : asBits next.1 = signedNode key layer tree leaf code i := by
      rw [hpk, hsecret, hd] at hw
      exact hw
    have hn : next.1.val.map (fun b => UInt8.ofBitVec b.bv) =
        HashSig.littleEndianBytes 18 (signedNode key layer tree leaf code i) := by
      rw [← hv]
      exact (asBits_bytes next.1).symm
    obtain ⟨ht, hf⟩ := ih (start+1) next.2 (output.setSlice! (4+start*18) next.1.val)
      (by omega) (by simpa only [List.length_setSlice!] using hout) (hsame.trans hhead)
    simp only [WotsSignSource.signCollect]
    have hoff : 18*start+18 = 18*(start+1) := by omega
    change (WotsSignSource.signCollect digits n (start+1) next.2 (output.setSlice! (4+start*18) next.1.val)
      {reader with offset := 18*start+18}).2.map _ = _ ∧
      (WotsSignSource.signCollect digits n (start+1) next.2 (output.setSlice! (4+start*18) next.1.val)
      {reader with offset := 18*start+18}).1.val.take 32 = _
    rw [hoff]
    constructor
    · rw [ht]
      simp only [List.map_setSlice!]
      have hnode : (next.1.val.map (fun b => UInt8.ofBitVec b.bv)).length = 18 := by simp
      have hroom : (4+start*18)+18 ≤ (output.map (fun b => UInt8.ofBitVec b.bv)).length := by
        simp only [List.length_map]; omega
      have hcut : 4+(start+1)*18 = (4+start*18)+18 := by omega
      have htail : 4+(start+1+n)*18 = (4+start*18)+18+n*18 := by omega
      have hfinal : 4+(start+(n+1))*18 = (4+start*18)+18+n*18 := by omega
      rw [hcut, htail, hfinal, overwrite_take _ _ _ hnode hroom, overwrite_drop _ _ _ _ hnode hroom,
        hn, endBytes_succ _ start n hi]
      simp only [List.append_assoc, i]
    · exact hf.trans hsame

end RustCrypto.WotsEthlib

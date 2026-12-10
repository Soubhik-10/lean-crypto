module
public import RustCrypto.Wots.Signing.Bridge
public import RustCrypto.Wots.Encoding.SearchBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge
open Sphincs (Layer TreeIndex TreeLeafIndex ChainIndex)
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsSignFrom)
open Sphincs.Verification (encode)

private theorem encoded_digit (digits : WotsSignSource.Digits) (code : Sphincs.Encoding)
    (h : digitValues digits = statementDigits code) (i : ChainIndex) :
    digits[i.val]!.val = (code i).val := by
  have hi : i.val < 72 := i.isLt
  have hlen : i.val < digits.val.length := by simpa using hi
  have hj : i.val < (statementDigits code).length := by rw [statementDigits, List.length_ofFn]; exact i.isLt
  have he := congrArg (fun xs : List Nat => xs[i.val]!) h
  rw [getElem!_pos (digitValues digits) i.val (by simpa [digitValues] using hi),
    getElem!_pos (statementDigits code) i.val hj] at he
  rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos digits.val i.val hlen]
  simpa only [digitValues, statementDigits, List.getElem_map, List.getElem_ofFn] using he

private theorem full_payload (values : ChainIndex → Sphincs.Digest) :
    endBytes values 0 72 = Sphincs.digestsPayload values := by
  unfold endBytes Sphincs.digestsPayload
  rw [List.drop_zero, List.take_of_length_le (by rw [List.length_ofFn]; decide)]

/-- Success serializes the release's counter followed by all 72 chain digests.
Exhaustion propagates unchanged; both exits retain the caller's tree prefix. -/
@[step] theorem sign_statement (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (address : Address) (seed message : Node) (secret : Aeneas.Std.Array U8 32#usize) (output : Slice U8) (limit : U64)
    (hpk : asBits seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = treePrefix seed layer tree) (hsize : 1300 ≤ output.val.length) :
    lean_sphincs.wots.sign address secret (stepWord leaf.val) message output limit ⦃ out =>
      out.2.1.val.take 27 = address.val.take 27 ∧
      match otsSignFrom (m := Id) LeanVM.Semantics.keccakF1600 key layer tree leaf (TweakableBridge.nativeNode message) limit.val 0 with
      | none => out.1 = none ∧ out.2.2 = output
      | some (counter, values) => out.1 = some () ∧
          out.2.2.val.map (fun b => UInt8.ofBitVec b.bv) =
            HashSig.bigEndianBytes 4 counter ++ Sphincs.digestsPayload values ++
              (output.val.map (fun b => UInt8.ofBitVec b.bv)).drop 1300 ⦄ := by
  let pair := stepWord leaf.val
  let initial := WotsSource.domain address 7#u32 pair
  have hi : initial.val.take 40 = typedKeyHead seed layer tree leaf .wotsEncoding 0 0 := by
    rw [show initial.val.take 40 = _ from domain_head address 7#u32 pair, hframe]
    simp [treePrefix, typedKeyHead, headBytes, pair, stepWord, Sphincs.AddressType.word, List.append_assoc]
    decide +kernel
  have hinit : initial.val.take 27 = treePrefix seed layer tree := by
    have h := congrArg (List.take 27) hi
    simpa [List.take_take, treePrefix, typedKeyHead, headBytes, List.take_append, List.take_of_length_le,
      List.append_assoc] using h
  have hp : (initial.val.take 40).map (fun b => UInt8.ofBitVec b.bv) =
      HashSig.littleEndianBytes 18 key.publicSeed ++ (Sphincs.keyAddress .wotsEncoding layer tree leaf 0 0).toBytes := by
    have hbytes : HashSig.littleEndianBytes 18 (asBits seed) = (native seed).toList := asBits_bytes seed
    rw [hi, key_head_native, ← hpk, hbytes]
  have hs := search_statement (initial.val.take 40) message key.publicSeed layer tree leaf hp limit.val 0
  apply WP.spec_mono (WotsSignSource.sign_spec address secret pair message output limit hsize)
  intro out ho
  dsimp only at ho
  rw [← Implementation.search_eq_otsSignFrom LeanVM.Semantics.keccakF1600 key layer tree leaf (TweakableBridge.nativeNode message) limit.val 0]
  simp only [Sphincs.counterBits]
  cases hsrc : CounterSearch.search (initial.val.take 40) message 0 limit.val with
  | none =>
    rw [hsrc] at hs ho
    cases href : Implementation.search (fun n => encode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree leaf
        (TweakableBridge.nativeNode message) (BitVec.ofNat 32 n)) limit.val 0 with
    | none =>
      have h27 := congrArg (List.take 27) ho.2.2
      simp only [List.take_take, show min 27 40 = 27 by decide] at h27
      exact ⟨h27.trans (hinit.trans hframe.symm), ho.1, ho.2.1⟩
    | some val => rw [href] at hs; contradiction
  | some sv =>
    obtain ⟨counter, digits⟩ := sv
    rw [hsrc] at hs ho
    cases href : Implementation.search (fun n => encode (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree leaf
        (TweakableBridge.nativeNode message) (BitVec.ofNat 32 n)) limit.val 0 with
    | none => rw [href] at hs; contradiction
    | some val =>
      obtain ⟨c, code⟩ := val
      rw [href] at hs
      simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at hs
      obtain ⟨hok, searched, hpre, hout⟩ := ho
      have h27 := congrArg (List.take 27) hpre
      have hf : searched.val.take 27 = treePrefix seed layer tree := by
        simp only [List.take_take, show min 27 40 = 27 by decide] at h27
        exact h27.trans hinit
      let chain := WotsSource.domain (WotsSource.prfAddress searched pair) 0#u32 pair
      let reader := WotsSource.chainReader searched secret pair
      let buf := output.val.setSlice! 0 (core.num.U32.to_be_bytes counter).val
      have hchain := chain_setup_head searched seed layer tree leaf hf
      have ⟨hb, hn⟩ := sign_collect_statement key layer tree leaf seed secret searched digits code hpk hsk hf
        (encoded_digit digits code hs.2) 72 0 chain buf (by decide) (by simpa [buf] using hsize) hchain
      have hr := reader_zero reader (by simp only [reader, WotsSource.chainReader, Implementation.Shake256.finalize])
      change (WotsSignSource.signCollect digits 72 0 chain buf {reader with offset := 18*0}).2.map _ = _ at hb
      change (WotsSignSource.signCollect digits 72 0 chain buf {reader with offset := 18*0}).1.val.take 32 = _ at hn
      rw [hr] at hb hn
      have ha := congrArg (fun p : Address × List U8 => p.1.val.take 27) hout
      have h27' := congrArg (List.take 27) (hn.trans hchain)
      constructor
      · rw [ha]
        simpa [List.take_take, chainHead, typedKeyHead, headBytes, treePrefix, List.take_append,
          List.take_of_length_le, List.append_assoc, hframe] using h27'
      · simp only [Option.map_some, Implementation.sequenceFin_id]
        refine ⟨hok, ?_⟩
        have h := congrArg (fun p : Address × List U8 => p.2.map (fun b => UInt8.ofBitVec b.bv)) hout
        rw [h, hb, full_payload]
        have hbe := be32 counter
        rw [native_list] at hbe
        simp only [buf, List.map_setSlice!, hbe, hs.1]
        have hm : min 4 output.val.length = 4 := Nat.min_eq_left (by omega)
        simp [List.setSlice!, List.take_of_length_le, HashSig.bigEndianBytes,
          hm]
        rfl

end RustCrypto.WotsEthlib

module
public import RustCrypto.Wots.Prf
public import RustCrypto.Wots.Ethlib
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsEthlib
open RustCrypto.WotsChain RustCrypto.AddressBridge
open Sphincs (Layer TreeIndex TreeLeafIndex ChainIndex Digest)
open Sphincs.KeyGenerationAndSigning (ExpandedKey otsPublicLeaf otsSecrets)
open Sphincs.Verification (chainWalk leafHash)

def treePrefix (seed : Node) (layer : Layer) (tree : TreeIndex) : List U8 :=
  seed.val ++ [UScalar.cast .U8 (stepWord layer.val)] ++ (core.num.U64.to_be_bytes (⟨BitVec.ofNat 64 tree.val⟩ : U64)).val

private def endpoint (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex) (i : ChainIndex) :=
  chainWalk (m := Id) LeanVM.Semantics.keccakF1600 key.publicSeed layer tree leaf i 0 3
    ((otsSecrets (m := Id) LeanVM.Semantics.keccakF1600 key layer tree leaf) i)

def endBytes (ends : ChainIndex → Digest) (start fuel : Nat) :=
  (((List.ofFn ends).drop start).take fuel).flatMap (HashSig.littleEndianBytes 18)


theorem endBytes_succ (values : ChainIndex → Digest) (start fuel : Nat) (h : start < Sphincs.chainCount) :
    endBytes values start (fuel+1) =
      HashSig.littleEndianBytes 18 (values ⟨start, h⟩) ++ endBytes values (start+1) fuel := by
  unfold endBytes
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp only [List.take_succ_cons, List.getElem_ofFn]
  exact List.flatMap_cons

theorem chain_setup_head (initial : Address) (seed : Node) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (hp : initial.val.take 27 = treePrefix seed layer tree) :
    (WotsSource.domain (WotsSource.prfAddress initial (stepWord leaf.val)) 0#u32 (stepWord leaf.val)).val.take 32 =
      chainHead seed layer tree leaf := by
  simp [WotsSource.prfAddress, WotsSource.domain, positioned, chainHead, typedKeyHead,
    headBytes, List.set_eq_take_append_cons_drop, List.setSlice!, List.take_append,
    List.drop_append, List.take_of_length_le, List.append_assoc, hp, treePrefix]
  decide +kernel

private theorem collect_statement (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (initial : Address)
    (hpk : asBits seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : initial.val.take 27 = treePrefix seed layer tree) (fuel : Nat) :
    ∀ (start : Nat) (address : Address) (ends : List U8), start+fuel ≤ 72 →
      address.val.take 32 = chainHead seed layer tree leaf →
      let r := WotsSource.chainReader initial secret (stepWord leaf.val)
      let out := WotsSource.publicCollect fuel start address ends {r with offset := 18*start}
      out.2.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endBytes (endpoint key layer tree leaf) start fuel ∧ out.1.val.take 32 = address.val.take 32 := by
  induction fuel with
  | zero =>
    intro start address ends _ _
    simp [WotsSource.publicCollect, endBytes]
    rfl
  | succ n ih =>
    intro start address ends hbound hhead
    have hi : start < Sphincs.chainCount := by change start < 72; omega
    let i : ChainIndex := ⟨start, hi⟩
    let reader := WotsSource.chainReader initial secret (stepWord leaf.val)
    let cur := {reader with offset := 18*start}
    let next := WotsSource.publicStep address cur start
    have hp : (native seed).toList = HashSig.littleEndianBytes 18 key.publicSeed := by
      rw [← hpk]
      exact (asBits_bytes seed).symm
    have hsecret := WotsSource.streamNode_otsSecrets key layer tree leaf i initial seed secret hp hsk hframe
    change asBits (WotsSource.streamNode cur) = _ at hsecret
    obtain ⟨hwalk, hsame⟩ := walk_statement seed layer tree leaf i address (WotsSource.streamNode cur) 0 3 (by decide) hhead
    change asBits next.1 = _ at hwalk
    change next.2.val.take 32 = address.val.take 32 at hsame
    have hv : asBits next.1 = endpoint key layer tree leaf i := by
      rw [hpk, hsecret] at hwalk
      exact hwalk
    have hn : next.1.val.map (fun b => UInt8.ofBitVec b.bv) =
        HashSig.littleEndianBytes 18 (endpoint key layer tree leaf i) := by
      rw [← hv]
      exact (asBits_bytes next.1).symm
    obtain ⟨ht, hf⟩ := ih (start+1) next.2 (ends ++ next.1.val) (by omega) (hsame.trans hhead)
    have htail := endBytes_succ (endpoint key layer tree leaf) start n hi
    simp only [WotsSource.publicCollect]
    have hoff : 18*start+18 = 18*(start+1) := by omega
    change (WotsSource.publicCollect n (start+1) next.2 (ends ++ next.1.val) {reader with offset := 18*start+18}).2.map _ = _ ∧
      (WotsSource.publicCollect n (start+1) next.2 (ends ++ next.1.val) {reader with offset := 18*start+18}).1.val.take 32 = _
    rw [hoff]
    constructor
    · rw [ht, List.map_append, hn, htail, List.append_assoc]
    · exact hf.trans hsame

theorem reader_zero (r : Implementation.Shake256.Reader) (h : r.offset = 0) :
    {r with offset := 18*0} = r := by cases r; simp_all

theorem sequence_id {n : Nat} {α : Type} (f : Fin n → α) :
    HashSig.OverPermutation.sequenceFin (m := Id) f = f := by
  induction n with
  | zero => funext i; exact i.elim0
  | succ n ih =>
    funext i
    simp only [HashSig.OverPermutation.sequenceFin, Bind.bind, Pure.pure]
    rw [ih]
    split
    next hz => congr 1; apply Fin.ext; simpa using hz.symm
    next hz => congr 1; apply Fin.ext; simp; omega

/-- The 72 chain ends read by the source, compressed at the WOTS public-key address,
produce exactly the release's one-time public leaf. -/
theorem public_leaf_statement (key : ExpandedKey) (layer : Layer) (tree : TreeIndex) (leaf : TreeLeafIndex)
    (address : Address) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (hpk : asBits seed = key.publicSeed) (hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList)
    (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.public_leaf address secret (stepWord leaf.val) ⦃ out =>
      asBits out.1 = otsPublicLeaf (m := Id) LeanVM.Semantics.keccakF1600 key layer tree leaf ∧
      out.2.val.take 27 = address.val.take 27 ⦄ := by
  apply WP.spec_mono (WotsSource.public_leaf_spec address secret (stepWord leaf.val))
  intro out hout
  rw [hout]
  delta WotsSource.publicLeaf
  let pair := stepWord leaf.val
  let pk := WotsSource.domain address 1#u32 pair
  let chain := WotsSource.domain (WotsSource.prfAddress pk pair) 0#u32 pair
  have hpkhead : pk.val.take 40 = typedKeyHead seed layer tree leaf .wotsPublicKey 0 0 := by
    rw [show pk.val.take 40 = _ from domain_head address 1#u32 pair, hframe]
    simp [treePrefix, typedKeyHead, headBytes, pair, stepWord, Sphincs.AddressType.word, List.append_assoc]
    decide +kernel
  have hp27 : pk.val.take 27 = treePrefix seed layer tree := by
    have he := congrArg (List.take 27) hpkhead
    simpa [List.take_take, treePrefix, typedKeyHead, headBytes, List.take_append, List.take_of_length_le,
      List.append_assoc] using he
  have hchain := chain_setup_head pk seed layer tree leaf hp27
  have ⟨he, hf⟩ := collect_statement key layer tree leaf seed secret pk hpk hsk hp27 72 0
    chain (pk.val.take 40) (by decide) hchain
  let reader := WotsSource.chainReader pk secret pair
  have hreader := reader_zero reader (by simp only [reader, WotsSource.chainReader, Implementation.Shake256.finalize])
  change (WotsSource.publicCollect 72 0 chain (pk.val.take 40) {reader with offset := 18*0}).2.map _ = _ at he
  change (WotsSource.publicCollect 72 0 chain (pk.val.take 40) {reader with offset := 18*0}).1.val.take 32 = _ at hf
  rw [hreader] at he hf
  let out := WotsSource.publicCollect 72 0 chain (pk.val.take 40) reader
  constructor
  · rw [asBits, native_list, Aeneas.Std.Array.from_val]
    apply (RustCrypto.TweakableBridge.truncated_digest out.2).trans
    have hseed : HashSig.littleEndianBytes 18 key.publicSeed = (native seed).toList := by
      rw [← hpk]
      exact asBits_bytes seed
    change out.2.map _ = _ at he
    rw [he, hpkhead, key_head_native]
    simp only [otsPublicLeaf, Bind.bind, sequence_id, leafHash, Sphincs.Verification.tweakableHash,
      Sphincs.Verification.addressedHash, Pure.pure, Sphincs.hashDomainFields, Sphincs.addressedHashInput,
      hseed, List.append_assoc]
    congr 2
  · change out.1.val.take 27 = _
    have he := congrArg (List.take 27) (hf.trans hchain)
    simpa [List.take_take, chainHead, typedKeyHead, headBytes, List.take_append, List.take_of_length_le,
      List.append_assoc, treePrefix, hframe, out] using he

end RustCrypto.WotsEthlib

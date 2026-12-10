module
public import RustCrypto.Signing.Full.Model
public import RustCrypto.Verification.Message.Full
public import RustCrypto.Verification.Index
public import RustCrypto.Tree.Cache.Path
public import RustCrypto.Tree.Cache.New
public import RustCrypto.Fors.Signing.Full
public import RustCrypto.Signing.Full.Loop
public import RustCrypto.Signing.Full.Buffer
public import RustCrypto.Signing.Full.Constants
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open Sphincs.KeyGenerationAndSigning

def signFromKey (key : ExpandedKey) (message : HashSig.Message) (limit : Nat) : Except Nat (List UInt8) :=
  let π := LeanVM.Semantics.keccakF1600
  let pk := (keygenInternal (m := Id) π key).1
  let rho := prfMessage (m := Id) π key.secretPrfKey key.publicSeed message
  let d := Sphincs.Verification.messageDigest (m := Id) π pk rho message
  let idx := Sphincs.digestIndex d
  let (node, opening) := forsOpen (m := Id) π key idx (Sphincs.digestForsLeaves d)
  runStages key idx limit stages node
    (HashSig.littleEndianBytes 18 rho ++ (List.ofFn (fun t => (opening t).toBytes)).flatten)

def signBounded (secret : Sphincs.SecretKey) (message : HashSig.Message) (limit : Nat) : Except Nat (List UInt8) :=
  signFromKey (expandKey (m := Id) LeanVM.Semantics.keccakF1600 secret) message limit

private theorem cache_paths (key : ExpandedKey) (idx : Sphincs.Index) (cache : lean_sphincs.tree.TopTree)
    (hvalid : TopCache.validThrough cache.nodes key 10) : cachePaths key idx cache := by
  let leaf := Sphincs.leafOfIndex Sphincs.topLayer idx
  have hleaf : leaf.val < 1024 := leaf.isLt
  have hw : (stepWord leaf.val).val = leaf.val := by
    change leaf.val % 4294967296 = leaf.val
    exact Nat.mod_eq_of_lt (by omega)
  apply WP.spec_mono (TopCache.path_statement_spec cache (stepWord leaf.val) key (by rw [hw]; exact hleaf) hvalid)
  intro out hout
  rw [hout,hw]
  apply congrArg List.ofFn
  funext l
  have hz : Sphincs.treeOfIndex Sphincs.topLayer idx = 0 := by
    apply Fin.ext
    change idx.val / 67108864 = 0
    exact Nat.div_eq_of_lt idx.isLt
  simp only [pathValue,hz,BuildRoot.siblingIndex, Nat.shiftRight_eq_div_pow]
  rfl

private theorem randomizer_prefix (bytes : Aeneas.Std.Array U8 9930#usize) (rho : Node) :
    (bytes.val.setSlice! 0 rho.val).take 18 = rho.val := by
  have hlen : rho.val.length = 18 := rho.property
  have hroom : 0 + rho.val.length ≤ bytes.val.length := by rw [hlen,bytes.property]; decide
  simpa only [Nat.zero_add, hlen, List.take_zero, List.nil_append] using overwrite_prefix bytes.val rho.val 0 hroom

private theorem sign_parts (key : ExpandedKey) (msg : HashSig.Message) (limit : Nat)
    (rho : Sphincs.Digest) (d : Sphincs.MessageDigest) (idx : Sphincs.Index)
    (hr : rho = prfMessage (m := Id) LeanVM.Semantics.keccakF1600 key.secretPrfKey key.publicSeed msg)
    (hd : d = Sphincs.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
      (keygenInternal (m := Id) LeanVM.Semantics.keccakF1600 key).1 rho msg)
    (hi : idx = Sphincs.digestIndex d) :
    signFromKey key msg limit = runStages key idx limit stages (ForsSigning.canonicalSign key idx d).1
      (HashSig.littleEndianBytes 18 rho ++ (List.ofFn (fun t => ((ForsSigning.canonicalSign key idx d).2 t).toBytes)).flatten) := by
  subst rho
  subst d
  subst idx
  rfl

@[step] theorem sign_with_limit_statement
    (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) (limit : U64) :
    lean_sphincs.signing.sign_with_limit secret message limit ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message) limit.val ⦄ := by
  let key := expandKey (m := Id) LeanVM.Semantics.keccakF1600 (SigningBytes.statementSeed secret)
  have hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.secretSeed.bytes.toList := by
    change _ = (SigningBytes.statementSeed secret).bytes.toList
    simp [SigningBytes.statementSeed]
  unfold lean_sphincs.signing.sign_with_limit
  step with SigningBytes.expand_key_spec secret as ⟨seed,prf,hpk,hprf⟩
  change asBits seed = key.publicSeed at hpk
  change asBits prf = key.secretPrfKey at hprf
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head,backHead,hhead,hlen,hbackHead⟩
  step as ⟨copied,hcopied⟩
  have hp : (backHead copied).val.take 18 = seed.val := by
    rw [hbackHead,hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  step with ContextFrame.context_frame_spec (backHead copied) seed hp as ⟨a,ha⟩
  step with TopCache.new_statement_spec a seed secret key hpk hsk ha as ⟨cache,top,hvalid,htop⟩
  step as ⟨tail,backTail,htail,htailLen,hbackTail⟩
  step with TopCache.root_statement_spec cache key hvalid as ⟨root,hroot⟩
  have tailLen : tail.length = root.to_slice.length := by rw [htailLen]; simp
  step as ⟨copiedRoot,hcopiedRoot⟩
  step with MessageHashBridge.randomizer_statement_spec prf seed message as ⟨rho,hrho⟩
  rw [hpk,hprf] at hrho
  have hkey : (backTail copiedRoot).val = seed.val ++ root.val := by
    rw [hbackTail,hcopiedRoot,hbackHead,hcopied]
    simp [List.setSlice!,Aeneas.Std.Array.repeat_val,Aeneas.Std.Array.to_slice,List.take_of_length_le]
  step with MessageHashBridge.message_digest_statement_spec (backTail copiedRoot) message rho as ⟨digest,hd⟩
  let d : Sphincs.MessageDigest := asBits digest
  let idx := Sphincs.digestIndex d
  have hbytes : ForsDigest.digestBytes d = digest := WholeVerifier.digest_bytes_inverse digest
  have hfields : (⟨asBits (MessageHashBridge.keySeed (backTail copiedRoot)),asBits (MessageHashBridge.keyRoot (backTail copiedRoot))⟩ : Sphincs.PublicKeyFields) =
      (keygenInternal (m := Id) LeanVM.Semantics.keccakF1600 key).1 := by
    have h1 : MessageHashBridge.keySeed (backTail copiedRoot) = seed := by
      apply Aeneas.Std.Array.ext
      simp [MessageHashBridge.keySeed,hkey]
    have h2 : MessageHashBridge.keyRoot (backTail copiedRoot) = root := by
      apply Aeneas.Std.Array.ext
      simp [MessageHashBridge.keyRoot,hkey]
    have hv : asBits root = _ := hroot
    rw [h1,h2,hpk,hv]
    rfl
  rw [hfields] at hd
  step with WholeVerifier.fors_digest_size as ⟨size,hs⟩
  subst size
  rw [WholeVerifier.read_array_eq digest 35#usize (by scalar_tac)]
  simp only [bind_ok]
  step as ⟨i1,hi1⟩ <;> try scalar_tac
  rw [show i1 = 36#usize by scalar_tac, WholeVerifier.read_array_eq digest 36#usize (by scalar_tac)]
  simp only [bind_ok]
  step as ⟨i2,hi2⟩ <;> try scalar_tac
  rw [show i2 = 37#usize by scalar_tac, WholeVerifier.read_array_eq digest 37#usize (by scalar_tac)]
  simp only [bind_ok, lift, WholeVerifier.mask_shift, WholeVerifier.mask_sub, Aeneas.Std.Array.getElem!_Nat_eq]
  generalize htdef : (core.num.U32.from_be_bytes (Aeneas.Std.Array.make 4#usize
    [0#u8,digest.val[(35#usize).val]!,digest.val[(36#usize).val]!,digest.val[(37#usize).val]!]) &&& 262143#u32) = tree
  have ht : tree.val = MessageHashBridge.rawTree digest := htdef ▸ MessageHashBridge.masked_tree_val digest
  have hb : tree.val < 262144 := ht ▸ MessageHashBridge.raw_tree_bound digest
  step as ⟨shifted,hshifted⟩
  have hshift : shifted.val = tree.val*256 := by
    norm_num [Nat.shiftLeft_eq,U32.size,U32.numBits,UScalarTy.numBits] at hshifted
    omega
  step as ⟨i3,hi3⟩ <;> try scalar_tac
  rw [show i3 = 38#usize by scalar_tac, WholeVerifier.read_array_eq digest 38#usize (by scalar_tac)]
  simp only [bind_ok,Aeneas.Std.Array.getElem!_Nat_eq]
  let leaf := digest.val[38]!
  let sourceIndex := core.convert.num.FromU64U32.from (shifted ||| core.convert.num.FromU32U8.from leaf)
  have hisrc : sourceIndex.val = idx.val := by
    change (shifted ||| core.convert.num.FromU32U8.from leaf).val = (Sphincs.digestIndex d).val
    rw [UScalar.val_or,hshift,core.convert.num.FromU32U8.from_val_eq,Nat.mul_comm tree.val 256,
      ←Nat.two_pow_add_eq_or_of_lt (show leaf.val < 2^8 by scalar_tac) tree.val,MessageHashBridge.digest_index_native d,hbytes,ht]
    change 256 * _ + MessageHashBridge.rawLeaf digest = _
    omega
  have htree : core.convert.num.FromU64U32.from tree = (⟨BitVec.ofNat 64 (Sphincs.treeOfIndex 0 idx).val⟩ : U64) := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromU64U32.from_val_eq,ht]
    change _ = _ % 18446744073709551616
    rw [WholeVerifier.digest_bottom_tree,hbytes,Nat.mod_eq_of_lt (by have := MessageHashBridge.raw_tree_bound digest; omega)]
  have hleaf : core.convert.num.FromU32U8.from leaf = stepWord (Sphincs.leafOfIndex 0 idx).val := by
    apply UScalar.eq_of_val_eq
    change MessageHashBridge.rawLeaf digest = _ % 4294967296
    rw [WholeVerifier.digest_bottom_leaf,hbytes,Nat.mod_eq_of_lt (by have := MessageHashBridge.raw_leaf_bound digest; omega)]
  step as ⟨outRho,backRho,houtRho,hlenRho,hbackRho⟩
  have hlenRho' : outRho.length = rho.to_slice.length := by rw [hlenRho]; simp
  step as ⟨copiedRho,hcopiedRho⟩
  have hset := ContextFrame.set_tree_frame_spec top seed 0 (Sphincs.treeOfIndex 0 idx)
    (ContextFrame.tree_seed _ _ _ _ htop)
  rw [←htree,show stepWord (0:Sphincs.Layer).val = 0#u32 from rfl] at hset
  step with hset as ⟨af,hf⟩
  step as ⟨i4,hi4⟩ <;> try scalar_tac
  rw [show i4 = 38#usize by scalar_tac, WholeVerifier.read_array_eq digest 38#usize (by scalar_tac)]
  simp only [bind_ok,Aeneas.Std.Array.getElem!_Nat_eq]
  step with fors_size_spec as ⟨count,hcount⟩
  subst count
  step as ⟨e,he⟩ <;> try scalar_tac
  have he' : e.val = 5562 := by scalar_tac
  step as ⟨outF,backF,houtF,hlenF,hbackF⟩ <;> try scalar_tac
  have hlenF' : outF.val.length = 5544 := by dsimp only [Slice.length] at hlenF; omega
  have hfors := ForsSigning.sign_statement key idx d af seed secret outF (by omega) hf hpk hsk
  rw [hbytes,←hleaf] at hfors
  simp only [show (38#usize).val = 38 from rfl]
  step with hfors as ⟨node,last,outOpen,hnode,hlast,hopen⟩
  step as ⟨offset,hoffset⟩ <;> try scalar_tac
  have hfinish : offset = 5562#usize := by scalar_tac
  rw [hfinish]
  have hslice : outF.val.drop 5544 = [] := List.drop_eq_nil_of_le (by omega)
  have hremaining : (ForsSigning.asBytes outF.val).drop 5544 = [] := by simp [ForsSigning.asBytes, ←List.map_drop,hslice]
  rw [hremaining,List.append_nil] at hopen
  have hlenOpen : outOpen.val.length = 5544 := by
    have h := congrArg List.length hopen
    simpa only [ForsSigning.asBytes,List.length_map] using h.trans (ForsSigning.encoded_length key idx d)
  have hpacked : ((native (backF outOpen)).toList.take 5562) =
      HashSig.littleEndianBytes 18 (nativeNode rho) ++ (List.ofFn (fun t => ((ForsSigning.canonicalSign key idx d).2 t).toBytes)).flatten := by
    have hroom : 18+outOpen.val.length ≤ (backRho copiedRho).val.length := by simp [hlenOpen]
    rw [native_list, hbackF, ←List.map_take]
    rw [show 5562 = 18+outOpen.val.length by omega, FullSign.overwrite_prefix _ _ _ hroom, List.map_append]
    rw [hbackRho,hcopiedRho]
    have he : outOpen.val.map (fun b => UInt8.ofBitVec b.bv) = (List.ofFn (fun t => ((ForsSigning.canonicalSign key idx d).2 t).toBytes)).flatten := hopen
    rw [he]
    have hb : HashSig.littleEndianBytes 18 (nativeNode rho) = (native rho).toList := asBits_bytes rho
    apply congrArg (· ++ _)
    rw [hb, native_list]
    apply congrArg (List.map _)
    rw [show rho.to_slice.val = rho.val by simp only [Aeneas.Std.Array.to_slice,Slice.from_val]]
    exact randomizer_prefix (Aeneas.Std.Array.repeat 9930#usize 0#u8) rho
  step with loop_spec key idx seed secret limit cache last sourceIndex (backF outOpen) node hisrc hpk hsk
    (ContextFrame.tree_seed _ _ _ _ hlast) (cache_paths _ _ _ hvalid) as ⟨result,hresult⟩
  rw [hresult,hpacked,hnode]
  exact (sign_parts key (MessageHashBridge.asMessage message) limit.val (nativeNode rho) d idx hrho hd rfl).symm

end RustCrypto.FullSign

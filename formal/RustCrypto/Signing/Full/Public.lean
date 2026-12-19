module
public import RustCrypto.Signing.Full.Model
public import RustCrypto.Keygen.KeyGen
public import RustCrypto.Verification.Message.Full
public import RustCrypto.Verification.Index
public import RustCrypto.Tree.Cache.Path
public import RustCrypto.Tree.Cache.New
public import RustCrypto.Signing.Full.Loop
public import RustCrypto.Signing.Full.Buffer
public import RustCrypto.Fors.Signing.Full
public import RustCrypto.Signing.Randomizer
public import RustCrypto.Signing.Full.Constants
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.FullSign
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
local notation "π" => LeanVM.Semantics.keccakF1600
set_option maxRecDepth 4096
set_option maxHeartbeats 1500000
attribute [local irreducible] Sphincs.keccak Sphincs.forsSign Sphincs.randomizer Sphincs.position

private theorem found_stages (key : Sphincs.SigningKey) (msg : HashSig.Message) (limit idx : Nat)
    (rho : Sphincs.Bytes) (indices : List Nat)
    (h : Sphincs.randomizer (m := Id) π key msg.bytes.toList limit (Sphincs.toNat
       ((Sphincs.keccak (m := Id) π (key.prfKey ++ key.publicSeed ++ Sphincs.messageFrame ++ msg.bytes.toList)).take 18)) =
      some (rho,idx,indices)) :
    let p := Sphincs.position idx 0
    let f := Sphincs.forsSign (m := Id) π key.publicSeed key.seed p.1 p.2 indices
    signFromKey key msg limit = runStages key idx limit [0,1,2] f.1 (rho ++ f.2) := by
  dsimp only
  rw [signFromKey,runStages_three]
  simp only [Sphincs.valueBytes,h]
  cases he : Sphincs.position idx 0 with
  | mk tree leaf =>
    cases hf : Sphincs.forsSign (m := Id) π key.publicSeed key.seed tree leaf indices with
    | mk node fors => rfl


private theorem cache_paths (key : Sphincs.SigningKey) (idx : Nat) (cache : lean_sphincs.tree.TopTree)
    (hi : idx < 2^20) (hvalid : TopCache.valid cache key) (hh : key.keptHeight = 10)
    (hlevels : key.kept = BuildRoot.treeLevels key 2 0 10)
    (hsur : key.surrogates = TopCache.surrogateBytes key.publicSeed key.seed) : cachePaths key idx cache := by
  let leaf := (Sphincs.position idx 2).2
  have hl : leaf < 1024 := by
    unfold leaf Sphincs.position
    change idx / 1024 % 262144 < 1024
    omega
  have hv : (stepWord leaf).val = leaf := Nat.mod_eq_of_lt (by omega)
  apply WP.spec_mono (TopCache.path_statement_spec cache (stepWord leaf) key (by rw [hv]; exact hl) hvalid)
  intro p hp
  rw [hp,hv]
  simp only [pathValues,show ¬ (2 : Fin 3).val < Sphincs.topLayer by decide,ite_false,hh,hlevels,hsur]
  rfl

/-- The cached public key and top tree both correspond to the borrowed seed. -/
def prepared (secret : Aeneas.Std.Array U8 32#usize) (publicKey : Aeneas.Std.Array U8 36#usize)
    (top : lean_sphincs.tree.TopTree) : Prop :=
  let key := KeyGen.derived (SigningBytes.statementSeed secret)
  TopCache.valid top key ∧
    (native (MessageHashBridge.keySeed publicKey)).toList = key.publicSeed ∧
    (native (MessageHashBridge.keyRoot publicKey)).toList = key.root

@[step] theorem build_top_statement (secret : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (hpk' : nativeNode seed = (KeyGen.derived (SigningBytes.statementSeed secret)).publicSeed) :
    lean_sphincs.signing.build_top secret seed (Aeneas.Std.Array.repeat 36#usize 0#u8) ⦃ top pk =>
      prepared secret pk top ⦄ := by
  let key := KeyGen.derived (SigningBytes.statementSeed secret)
  obtain ⟨hS,_,_,_,_,_,hrootKey,_⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed secret)
  have hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed := by
    rw [hS]
    simp [SigningBytes.statementSeed]
  unfold lean_sphincs.signing.build_top
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step as ⟨head,backHead,hhead,hlen,hbackHead⟩
  step as ⟨copied,hcopied⟩
  have hp : (backHead copied).val.take 18 = seed.val := by
    rw [hbackHead,hcopied]
    simp [List.setSlice!, Aeneas.Std.Array.repeat_val, Aeneas.Std.Array.to_slice, List.take_of_length_le]
  step with ContextFrame.context_frame_spec (backHead copied) seed hp as ⟨a,ha⟩
  step with TopCache.new_statement_spec a seed secret key hpk' hsk ha as ⟨cache,top,hvalid,htop⟩
  step as ⟨tail,backTail,htail,htailLen,hbackTail⟩
  step with TopCache.root_statement_spec cache key hvalid as ⟨root,hr⟩
  have tailLen : tail.length = root.to_slice.length := by rw [htailLen]; simp
  step as ⟨copiedRoot,hcopiedRoot⟩
  have hb : (backTail copiedRoot).val = seed.val ++ root.val := by
    rw [hbackTail,hcopiedRoot,hbackHead,hcopied]
    simp [List.setSlice!,Aeneas.Std.Array.repeat_val,Aeneas.Std.Array.to_slice,List.take_of_length_le]
  have hs : (native (MessageHashBridge.keySeed (backTail copiedRoot))).toList = key.publicSeed := by
    simpa [MessageHashBridge.keySeed, native_list, hb, List.take_append, List.take_of_length_le] using hpk'
  have hroot : (native (MessageHashBridge.keyRoot (backTail copiedRoot))).toList = key.root := by
    rw [hrootKey]
    simpa [MessageHashBridge.keyRoot, native_list, hb, List.drop_append] using hr
  exact ⟨hvalid,hs,hroot⟩

@[step] theorem from_seed_statement (secret : Aeneas.Std.Array U8 32#usize) :
    lean_sphincs.signing.SigningKey.from_seed secret ⦃ out =>
      out.seed = secret ∧ prepared out.seed out.public_key out.top ⦄ := by
  obtain ⟨_,hP,_,_,_,_,_,_⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed secret)
  unfold lean_sphincs.signing.SigningKey.from_seed
  step with SigningBytes.expand_key_spec secret as ⟨seed,prf,hpk,hprf⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  step with build_top_statement secret seed (hpk.trans hP.symm) as ⟨cache,pk,hc⟩
  exact hc

@[step] theorem sign_prepared_statement (secret : Aeneas.Std.Array U8 32#usize)
    (message : Aeneas.Std.Array U8 36#usize) (limit : U64) (pk : Aeneas.Std.Array U8 36#usize)
    (cache : lean_sphincs.tree.TopTree) (initial : Node) (hc : prepared secret pk cache)
    (hinit : let key := KeyGen.derived (SigningBytes.statementSeed secret)
             nativeNode initial = (Sphincs.keccak (m := Id) π
               (key.prfKey ++ key.publicSeed ++ Sphincs.messageFrame ++ (MessageHashBridge.asMessage message).bytes.toList)).take 18) :
    lean_sphincs.signing.sign_prepared secret message limit pk cache initial ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message) limit.val ⦄ := by
  let key := KeyGen.derived (SigningBytes.statementSeed secret)
  let seed := MessageHashBridge.keySeed pk
  obtain ⟨hvalid,hs,hroot⟩ := hc
  obtain ⟨hS,_,_,hh,hlevels,hsur,_,_⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed secret)
  have hsk : secret.val.map (fun b => UInt8.ofBitVec b.bv) = key.seed := by
    rw [hS]
    simp [SigningBytes.statementSeed]
  have hpk' : nativeNode seed = key.publicSeed := hs
  have hp : pk.val.take 18 = seed.val := by simp [seed, MessageHashBridge.keySeed]
  unfold lean_sphincs.signing.sign_prepared
  step with ContextFrame.context_frame_spec pk seed hp as ⟨a,ha⟩
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray]
  step with Randomizer.find_randomizer_statement_spec pk message initial limit key hs hroot hh as ⟨choice,hchoice,hbound⟩
  change nativeNode initial = _ at hinit
  rw [show (native initial).toList = _ from hinit] at hchoice
  change _ ⦃ result => nativeResult result = signFromKey key (MessageHashBridge.asMessage message) limit.val ⦄
  cases choice with
  | none =>
    simp only [Option.map_none] at hchoice
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual, core.convert.FromSame.from,
      nativeResult]
    rw [signFromKey]
    simp only [Sphincs.valueBytes]
    rw [← hchoice]
    step*
    rfl
  | some found =>
    obtain ⟨rho,d,i⟩ := found
    have hib := (hbound (rho,d,i) rfl).1
    simp only [Option.map_some] at hchoice
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_ok,
      WholeVerifier.bottom_height_eq]
    have htake := LayerInput.take_layer_typed_spec i (0 : Fin 3) i.val (by simp)
    rw [show (0 : Fin 3).val = 0 from rfl] at htake
    step with htake as ⟨leaf,tree,hl,ht⟩
    have hl' : leaf = stepWord (Sphincs.position i.val 0).2 := by
      apply UScalar.eq_of_val_eq
      change leaf.val = _ % 4294967296
      rw [← hl,Nat.mod_eq_of_lt (by scalar_tac)]
    have ht' : tree = (⟨BitVec.ofNat 64 (Sphincs.position i.val 0).1⟩ : U64) := by
      apply UScalar.eq_of_val_eq
      change tree.val = _ % 18446744073709551616
      rw [← ht,Nat.mod_eq_of_lt (by scalar_tac)]
    step as ⟨outRho,backRho,hrhoStart,hrhoLen,hrhoBack⟩
    have rhoLen : outRho.length = rho.to_slice.length := by rw [hrhoLen]; simp
    step as ⟨copiedRho,hcopiedRho⟩
    rw [ht']
    have hset := ContextFrame.set_tree_frame_spec a seed 0 (Sphincs.position i.val 0).1 ha
    rw [show stepWord 0 = 0#u32 from rfl] at hset
    step with hset as ⟨af,hf⟩
    step with fors_size_spec as ⟨count,hcount⟩
    subst count
    step as ⟨e,he⟩
    have he' : e.val = 3186 := by scalar_tac
    step as ⟨outF,backF,houtF,hlenF,hbackF⟩
    have hlenF' : outF.val.length = 3168 := by dsimp only [Slice.length] at hlenF; omega
    rw [hl']
    step with ForsSigning.sign_statement key i.val d af seed secret outF (by omega) hf hpk' hsk
      as ⟨node,last,outOpen,hnode,hlast,hopen⟩
    step as ⟨offset,hoffset⟩
    rw [show offset = 3186#usize by scalar_tac]
    have hrem : (ForsSigning.asBytes outF.val).drop 3168 = [] := by simp [ForsSigning.asBytes, ←List.map_drop, List.drop_eq_nil_iff.mpr hlenF'.le]
    rw [hrem,List.append_nil] at hopen
    have hn : outOpen.val.length = 3168 := by
      have h := congrArg List.length hopen
      simpa only [ForsSigning.asBytes,List.length_map] using h.trans (ForsSigning.encoded_length key i.val d)
    have hpacked : (native (backF outOpen)).toList.take 3186 =
        nativeNode rho ++ (ForsSigning.canonicalSign key i.val d).2 := by
      rw [native_list, hbackF, ←List.map_take]
      have hroom : 18+outOpen.val.length ≤ (backRho copiedRho).val.length := by simp [hn]
      rw [show 3186 = 18+outOpen.val.length by omega, overwrite_prefix _ _ _ hroom, List.map_append]
      apply congrArg₂ List.append _ hopen
      have hraw : (backRho copiedRho).val.take 18 = rho.val := by
        rw [hrhoBack,hcopiedRho]
        simp only [Aeneas.Std.Array.to_slice, Slice.from_val]
        change (((Aeneas.Std.Array.repeat 5646#usize 0#u8).val).setSlice! 0 rho.val).take 18 = rho.val
        simpa only [Nat.zero_add,show rho.val.length = 18 from rho.property,List.take_zero,List.nil_append] using
          overwrite_prefix (Aeneas.Std.Array.repeat 5646#usize 0#u8).val rho.val 0 (by rw [rho.property, (Aeneas.Std.Array.repeat 5646#usize 0#u8).property]; decide)
      rw [hraw]
      exact (native_list rho).symm
    step with loop_spec key i.val seed secret limit cache last i (backF outOpen) node rfl hpk' hsk
      (ContextFrame.tree_seed _ _ _ _ hlast) (cache_paths key i.val cache hib hvalid hh hlevels (by simpa only [← hS] using hsur))
      as ⟨result,hresult⟩
    rw [hresult,hpacked,hnode]
    exact (found_stages key _ _ _ _ _ hchoice.symm).symm

@[step] theorem sign_with_limit_statement
    (secret : Aeneas.Std.Array U8 32#usize) (message : Aeneas.Std.Array U8 36#usize) (limit : U64) :
    lean_sphincs.signing.sign_with_limit secret message limit ⦃ out =>
      nativeResult out = signBounded (SigningBytes.statementSeed secret) (MessageHashBridge.asMessage message) limit.val ⦄ := by
  unfold lean_sphincs.signing.sign_with_limit
  let key := KeyGen.derived (SigningBytes.statementSeed secret)
  obtain ⟨_,hP,hK,_,_,_,_,_⟩ := KeyGen.keygen_fields (SigningBytes.statementSeed secret)
  step with SigningBytes.expand_key_spec secret as ⟨seed,prf,hpk,hprf⟩
  have hpk' : (native seed).toList = key.publicSeed := hpk.trans hP.symm
  have hprf' : (native prf).toList = key.prfKey := hprf.trans hK.symm
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
  step with build_top_statement secret seed hpk' as ⟨cache,pk,hc⟩
  step with MessageHashBridge.randomizer_statement_spec prf seed message as ⟨initial,hinit⟩
  rw [hprf',hpk'] at hinit
  exact sign_prepared_statement secret message limit pk cache initial hc hinit

end RustCrypto.FullSign

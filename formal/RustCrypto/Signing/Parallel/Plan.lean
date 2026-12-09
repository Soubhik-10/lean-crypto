module
public import RustCrypto.Signing.Full.Loop
public import RustCrypto.Verification.Message.IndexMachine
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelPlan
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 700000
set_option maxRecDepth 8192

abbrev Keys := Aeneas.Std.Array (U64 × U32) 3#usize

def keyPair (index : Nat) (layer : EthLib.Cryptography.Sphincs.Layer) : U64 × U32 :=
  let key := EthLib.Cryptography.Sphincs.OtsKey.ofIndex layer index
  (treeWord key.tree,stepWord key.leaf)

def keysAgree (keys : Keys) (index : Nat) : Prop :=
  ∀ layer : EthLib.Cryptography.Sphincs.Layer, keys[layer.toNat]! = keyPair index layer

@[step] theorem layer_body_spec (index : Nat) (sourceIndex : U64) (keys : Keys) (stage : Usize)
    (layer : EthLib.Cryptography.Sphincs.Layer) (hstage : stage.val = layer.toNat)
    (hindex : sourceIndex.val = index/2^layer.below) :
    lean_sphincs.signing_tasks.layer_keys_loop.body sourceIndex keys stage ⦃ out =>
      match out with
      | .done _ => False
      | .cont (nextIndex,nextKeys,nextStage) =>
          nextStage.val = stage.val+1 ∧
          nextIndex.val = (EthLib.Cryptography.Sphincs.OtsKey.ofIndex layer index).tree ∧
          nextKeys = keys.set stage (keyPair index layer) ⦄ := by
  unfold lean_sphincs.signing_tasks.layer_keys_loop.body
  simp only [lift,bind_ok]
  have hstageBound : stage.val < 3 := by rw [hstage]; cases layer <;> decide
  have hrun : stage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
    simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq]
    scalar_tac
  rw [ite_eq_left hrun]
  step as ⟨height,hheight⟩
  have hh : height = stepWord layer.height := by
    have he : height = lean_sphincs.params.LAYER_HEIGHTS.val[stage.val]! := by
      rw [getElem!_pos _ stage.val (by scalar_tac)]
      exact hheight
    rw [he,hstage,FullSign.height_index]
  rw [hh]
  step with LayerInput.take_layer_typed_spec sourceIndex layer index hindex as ⟨leaf,nextIndex,hleaf,htree,htreeVal⟩
  step as ⟨nextKeys,hnextKeys⟩
  step as ⟨nextStage,hnextStage⟩
  refine ⟨hnextStage,htreeVal,?_⟩
  rw [hnextKeys,hleaf,htree]
  rfl

def invariant (index : Nat) (state : U64 × Keys × Usize) : Prop :=
  state.2.2.val ≤ 3 ∧ state.1.val = index/2^(FullSign.stageBelow state.2.2.val) ∧
  ∀ layer : EthLib.Cryptography.Sphincs.Layer,
    layer.toNat < state.2.2.val → state.2.1[layer.toNat]! = keyPair index layer

/-- The actual index loop fills every layer's canonical tree and leaf in order. -/
@[step] theorem loop_spec (sourceIndex : U64) (keys : Keys) (index : Nat) (hindex : sourceIndex.val = index) :
    lean_sphincs.signing_tasks.layer_keys_loop sourceIndex keys 0#usize ⦃ out => keysAgree out index ⦄ := by
  unfold lean_sphincs.signing_tasks.layer_keys_loop
  apply loop.spec_decr_nat (fun state : U64 × Keys × Usize => 3-state.2.2.val) (invariant index)
  · rintro ⟨currentIndex,currentKeys,currentStage⟩ ⟨hstage,hcurrentIndex,hvalues⟩
    dsimp only at hstage hcurrentIndex hvalues
    dsimp only
    by_cases hrun : currentStage.val < 3
    · have hex : ∃ layer : EthLib.Cryptography.Sphincs.Layer, currentStage.val = layer.toNat := by
        have hc : currentStage.val = 0 ∨ currentStage.val = 1 ∨ currentStage.val = 2 := by omega
        rcases hc with h | h | h
        · exact ⟨.bottom,h⟩
        · exact ⟨.middle,h⟩
        · exact ⟨.top,h⟩
      obtain ⟨layer,hlayer⟩ := hex
      have hi : currentIndex.val = index/2^layer.below := by rw [hcurrentIndex,hlayer,FullSign.stage_below]
      apply WP.spec_mono (layer_body_spec index currentIndex currentKeys currentStage layer hlayer hi)
      intro result hresult
      cases result with
      | done value => exact False.elim hresult
      | cont state =>
        rcases state with ⟨nextIndex,nextKeys,nextStage⟩
        rcases hresult with ⟨hnextStage,hnextIndex,hnextKeys⟩
        dsimp only [invariant]
        refine ⟨⟨by omega,?_,?_⟩,by omega⟩
        · rw [hnextIndex,hnextStage,hlayer,FullSign.next_stage_index]
        · intro other hother
          rw [hnextKeys,TopCache.array_set_read currentKeys currentStage (keyPair index layer) other.toNat
            (by cases other <;> decide)]
          by_cases heq : other.toNat = currentStage.val
          · rw [ite_eq_left heq]
            have hsame : other = layer := by
              have hn : other.toNat = layer.toNat := heq.trans hlayer
              cases other <;> cases layer <;> simp_all [EthLib.Cryptography.Sphincs.Layer.toNat]
            rw [hsame]
          · rw [ite_eq_right heq]
            exact hvalues other (by omega)
    · have hc : currentStage.val = 3 := by omega
      unfold lean_sphincs.signing_tasks.layer_keys_loop.body
      simp only [lift,bind_ok]
      have hstop : ¬currentStage < Slice.len (Aeneas.Std.Array.to_slice lean_sphincs.params.LAYER_HEIGHTS) := by
        simp [Slice.len,Aeneas.Std.Array.to_slice,Slice.from_val,RustIndex.layer_heights_eq]
        scalar_tac
      simp only [ite_eq_right hstop,WP.spec_ok]
      intro layer
      exact hvalues layer (by rw [hc]; cases layer <;> decide)
  · refine ⟨by scalar_tac,?_,?_⟩
    · change sourceIndex.val = index/2^0
      simpa only [Nat.pow_zero,Nat.div_one] using hindex
    · intro layer hstage
      cases layer <;> simp [EthLib.Cryptography.Sphincs.Layer.toNat] at hstage

/-- Digest masking and all three actual machine-word layer selections agree with the specification. -/
@[step] theorem layer_keys_ethlib_spec (digest : Aeneas.Std.Array U8 34#usize) :
    lean_sphincs.signing_tasks.layer_keys digest ⦃ out =>
      keysAgree out (EthLib.Cryptography.Sphincs.digestIndex (ForsDigest.nativeDigest digest)) ⦄ := by
  unfold lean_sphincs.signing_tasks.layer_keys
  step as ⟨d30,hd30⟩
  step as ⟨d31,hd31⟩
  step as ⟨d32,hd32⟩
  have h30 : d30 = digest.val[30]! := by rw [getElem!_pos _ 30 (by scalar_tac)]; exact hd30
  have h31 : d31 = digest.val[31]! := by rw [getElem!_pos _ 31 (by scalar_tac)]; exact hd31
  have h32 : d32 = digest.val[32]! := by rw [getElem!_pos _ 32 (by scalar_tac)]; exact hd32
  rw [h30,h31,h32]
  simp only [lift,bind_ok]
  step as ⟨power,hpower⟩
  have hpowerVal : power.val = 262144 := by
    norm_num [Nat.shiftLeft_eq,U32.size,U32.numBits,UScalarTy.numBits] at hpower
    exact hpower
  step as ⟨mask,hmask⟩
  have hmaskEq : mask = 262143#u32 := by apply UScalar.eq_of_val_eq; scalar_tac
  rw [hmaskEq]
  have htree := MessageHashBridge.masked_tree_val digest
  have htreeBound := MessageHashBridge.raw_tree_bound digest
  step as ⟨shifted,hshifted⟩
  have hshiftVal : shifted.val = MessageHashBridge.rawTree digest*256 := by
    rw [htree] at hshifted
    norm_num [Nat.shiftLeft_eq,U32.size,U32.numBits,UScalarTy.numBits] at hshifted
    omega
  step as ⟨d33,hd33⟩
  have h33 : d33 = digest.val[33]! := by rw [getElem!_pos _ 33 (by scalar_tac)]; exact hd33
  rw [h33]
  generalize hidxDef : EthLib.Cryptography.Sphincs.digestIndex (ForsDigest.nativeDigest digest) = idx
  generalize hsourceDef : core.convert.num.FromU64U32.from
    (shifted ||| core.convert.num.FromU32U8.from digest.val[33]!) = sourceIndex
  have hsourceIndex : sourceIndex.val = idx := by
    rw [←hsourceDef,←hidxDef]
    rw [core.convert.num.FromU64U32.from_val_eq,UScalar.val_or,core.convert.num.FromU32U8.from_val_eq,hshiftVal]
    rw [Nat.mul_comm (MessageHashBridge.rawTree digest) 256]
    rw [←Nat.two_pow_add_eq_or_of_lt (show (digest.val[33]!).val < 2^8 by scalar_tac)]
    simpa only [show (2:Nat)^8 = 256 from rfl,MessageHashBridge.rawLeaf,Nat.mul_comm] using
      (MessageHashBridge.digest_index_native digest).symm
  exact loop_spec sourceIndex (Aeneas.Std.Array.repeat 3#usize (0#u64,0#u32)) idx hsourceIndex

/-- The actual parallel signing plan derives the canonical randomizer, digest and layer addresses. -/
@[step] theorem plan_ethlib_spec (secret message publicKey : Aeneas.Std.Array U8 32#usize) (seed root : Node)
    (hseed : nativeNode seed = KeyMaterial.publicSeed (nativeSeed secret))
    (hkey : publicKey.val = seed.val ++ root.val) :
    lean_sphincs.signing_tasks.plan secret message publicKey ⦃ out =>
      nativeNode out.rho = EthLib.Cryptography.Sphincs.prfMsg EthLib.Cryptography.Sphincs.hashId
        (KeyMaterial.secretPrf (nativeSeed secret)) (nativeNode seed) (nativeSeed message) ∧
      ForsDigest.nativeDigest out.digest = EthLib.Cryptography.Sphincs.hMsg EthLib.Cryptography.Sphincs.hashId
        (nativeNode out.rho) (nativeNode seed) (nativeNode root) (nativeSeed message) ∧
      keysAgree out.layers (EthLib.Cryptography.Sphincs.digestIndex (ForsDigest.nativeDigest out.digest)) ⦄ := by
  unfold lean_sphincs.signing_tasks.plan
  step with KeyMaterial.expand_key_ethlib_spec secret as ⟨preparedSeed,skPrf,hpreparedSeed,hskPrf⟩
  have heq : preparedSeed = seed := by
    apply Aeneas.Std.Array.ext
    apply ByteBridge.native_list_injective
    have hv := congrArg Vector.toList (hpreparedSeed.trans hseed.symm)
    simpa only [native_node_list] using hv
  subst preparedSeed
  step with MessageHashBridge.randomizer_ethlib_spec skPrf message seed as ⟨rho,hrho⟩
  step with MessageHashBridge.message_digest_ethlib_spec publicKey message rho seed root hkey as ⟨digest,hdigest⟩
  step with layer_keys_ethlib_spec digest as ⟨keys,hkeys⟩
  exact ⟨by simpa only [hskPrf] using hrho,hdigest,hkeys⟩

end RustCrypto.ParallelPlan

module
public import RustCrypto.Verification.Decoded
public import RustCrypto.Verification.Index
public import RustCrypto.Serialization.Layout.ForsSimd
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge

private theorem packed_rho (bytes : Slice U8) (h : bytes.val.length = 9930) (hr : (18#usize).val ≤ bytes.val.length) :
    asBits (RustParser.readPrefix 18#usize bytes hr) = (signature bytes.val h).fields.randomizer := by
  rw [Layout.signature_fields]
  simp only [asBits, native_list, RustParser.readPrefix, Aeneas.Std.Array.from_val, packed_bytes, List.drop_zero, List.map_take]
  rfl

private theorem packed_fors (sig : Sphincs.Signature) (bytes : List U8)
    (hb : ForsForest.nativeBytes bytes = sig.bytes.toList.drop 18) (hr : 5544 ≤ bytes.length)
    (digest : Sphincs.MessageDigest) (seed : Node) (idx : Sphincs.Index) :
    ForsForest.canonicalRecover bytes digest seed idx =
      Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600 (asBits seed)
        idx (Sphincs.digestForsLeaves digest) sig.fields.forsOpening := by
  rw [Layout.canonical_recover_bytes bytes digest seed idx hr, hb]
  apply congrArg (Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600
    (asBits seed) idx (Sphincs.digestForsLeaves digest))
  funext i
  apply congrArg Sphincs.ForsTreeOpening.ofBytes
  have hi : i.val < 28 := i.isLt
  simp only [List.drop_take, List.take_take, List.drop_drop]
  change _ = (sig.bytes.toList.drop (18+198*i.val)).take (min 198 (5544-198*i.val))
  rw [Nat.min_eq_left (by omega)]

@[step] private theorem source_layer (wots : WotsRecover.ChainsContract)
    (address : Address) (reader : Slice U8) (sourceIndex : U64) (seed node : Node)
    (layer : Sphincs.Layer) (index : Sphincs.Index) (sig : Sphincs.Signature)
    (hindex : sourceIndex.val = index.val/2^(Sphincs.bitsBelowLayer layer))
    (hbytes : reader.val.map (fun b => UInt8.ofBitVec b.bv) = sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset layer))
    (hroom : 1300+18*Sphincs.layerHeight layer ≤ reader.val.length)
    (hseed : address.val.take 18 = seed.val) :
    lean_sphincs.verifier.recover_layer address reader sourceIndex (stepWord layer.val) (stepWord (Sphincs.layerHeight layer)) node ⦃ out =>
      out.1.map nativeNode = layerStep LeanVM.Semantics.keccakF1600 (asBits seed) index sig.fields layer (asBits node) ∧
      out.2.1.val.take 18 = seed.val ∧ out.2.2.2.val = (Sphincs.treeOfIndex layer index).val ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (1300+18*Sphincs.layerHeight layer)) ⦄ := by
  apply WP.spec_mono (LayerInput.recover_layer_with_backend wots address reader sourceIndex seed node layer index hindex hroom hseed)
  rintro out ⟨hout,hframe,hnext,hr⟩
  exact ⟨hout.trans (layer_root_decoded sig layer reader.val seed node index hbytes (by omega)),
    ContextFrame.tree_seed _ _ _ _ hframe,hnext,hr⟩

private theorem fors_size : lean_sphincs.params.FORS_DIGEST_BYTES ⦃ out => out = 35#usize ⦄ := by
  unfold lean_sphincs.params.FORS_DIGEST_BYTES
  simp only [lean_sphincs.params.FORS_TREES, lean_sphincs.params.FORS_HEIGHT]
  step*
  apply UScalar.eq_of_val_eq
  simp_all [Nat.ceilDiv_eq_add_pred_div]

private theorem mask_shift : ((1#u32 <<< 18#i32) : Result U32) = .ok 262144#u32 := by rfl
private theorem mask_sub : ((262144#u32 - 1#u32) : Result U32) = .ok 262143#u32 := by rfl

attribute [local irreducible] Sphincs.Verification.messageDigest Sphincs.Verification.forsRecover
  Sphincs.Verification.verifyLayers Sphincs.digestIndex layerStep Sphincs.Signature.fields Sphincs.PublicKey.fields
set_option maxHeartbeats 600000

private theorem reference_layers (π : LeanVM.Semantics.KeccakState → Id LeanVM.Semantics.KeccakState)
    (pk : Sphincs.PublicKeyFields) (msg : HashSig.Message) (sig : Sphincs.SignatureFields)
    (seed : Sphincs.PublicParameter) (d : Sphincs.MessageDigest) (idx : Sphincs.Index) (f : Sphincs.Digest)
    (hs : pk.publicSeed = seed) (hd : Sphincs.Verification.messageDigest (m := Id) π pk sig.randomizer msg = d)
    (hi : Sphincs.digestIndex d = idx)
    (hf : Sphincs.Verification.forsRecover (m := Id) π seed idx (Sphincs.digestForsLeaves d) sig.forsOpening = f) :
    referenceRootWith π pk msg sig = (layerStep π seed idx sig 0 f).bind
      (fun x => (layerStep π seed idx sig 1 x).bind (layerStep π seed idx sig 2)) := by
  simp only [referenceRootWith, hd, hi, hs, hf]
  exact three_layers _ _ _ _ _

/-- Every full-length source call recovers the same optional root as the release verifier. -/
theorem recover_root_with_backends (wots : WotsRecover.ChainsContract) (fors : ForsContract) : RootContract := by
  intro key message bytes hsize
  let seed := MessageHashBridge.keySeed key
  let sig := signature bytes.val hsize
  have hr : (18#usize).val ≤ bytes.val.length := by change 18 ≤ bytes.val.length; omega
  let rho := RustParser.readPrefix 18#usize bytes hr
  unfold lean_sphincs.verifier.recover_root
  simp only [lean_sphincs.signature.Reader.new, bind_ok, RustParser.take_success 18#usize bytes hr,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step with MessageHashBridge.message_digest_statement_spec key message rho as ⟨digest,hdigest⟩
  let d : Sphincs.MessageDigest := asBits digest
  let idx := Sphincs.digestIndex d
  have hbytes : ForsDigest.digestBytes d = digest := digest_bytes_inverse digest
  have hmsg : Sphincs.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
      (publicKey key).fields sig.fields.randomizer (MessageHashBridge.asMessage message) = d := by
    rw [public_fields, ← packed_rho bytes hsize hr]
    exact hdigest.symm
  step with fors_size as ⟨size,hs⟩
  subst size
  rw [read_array_eq digest 35#usize (by scalar_tac)]
  simp only [bind_ok]
  step as ⟨i1,hi1⟩
  have hi1' : i1 = 36#usize := by scalar_tac
  rw [hi1', read_array_eq digest 36#usize (by scalar_tac)]
  simp only [bind_ok]
  step as ⟨i2,hi2⟩
  have hi2' : i2 = 37#usize := by scalar_tac
  rw [hi2', read_array_eq digest 37#usize (by scalar_tac)]
  simp only [bind_ok, lift, mask_shift, mask_sub]
  step as ⟨i3,hi3⟩
  have hi3' : i3 = 38#usize := by scalar_tac
  rw [hi3', read_array_eq digest 38#usize (by scalar_tac)]
  simp only [bind_ok, Aeneas.Std.Array.getElem!_Nat_eq]
  generalize htdef : (core.num.U32.from_be_bytes (Aeneas.Std.Array.make 4#usize
    [0#u8,digest.val[(35#usize).val]!,digest.val[(36#usize).val]!,digest.val[(37#usize).val]!]) &&& 262143#u32) = tree
  generalize hldef : digest.val[(38#usize).val]! = leaf
  have ht : tree.val = MessageHashBridge.rawTree digest := htdef ▸ MessageHashBridge.masked_tree_val digest
  have hl : leaf.val = MessageHashBridge.rawLeaf digest := by rw [← hldef]; rfl
  have htb : tree.val < 262144 := ht ▸ MessageHashBridge.raw_tree_bound digest
  step as ⟨shifted,hshifted⟩
  have hshift : shifted.val = tree.val*256 := by
    norm_num [Nat.shiftLeft_eq,U32.size,U32.numBits,UScalarTy.numBits] at hshifted
    omega
  let sourceIndex := core.convert.num.FromU64U32.from (shifted ||| core.convert.num.FromU32U8.from leaf)
  have hisrc : sourceIndex.val = idx.val := by
    change (shifted ||| core.convert.num.FromU32U8.from leaf).val = (Sphincs.digestIndex d).val
    rw [UScalar.val_or,hshift,core.convert.num.FromU32U8.from_val_eq,Nat.mul_comm tree.val 256,
      ←Nat.two_pow_add_eq_or_of_lt (show leaf.val < 2^8 by scalar_tac) tree.val,
      MessageHashBridge.digest_index_native d,hbytes,ht,hl]
    omega
  step with ContextFrame.context_frame_spec key seed (by simp only [seed,MessageHashBridge.keySeed,Aeneas.Std.Array.from_val]) as ⟨address,haddress⟩
  have htre : tree.val = (Sphincs.treeOfIndex 0 idx).val := by rw [digest_bottom_tree,hbytes]; exact ht
  have hleaf : leaf.val = (Sphincs.leafOfIndex 0 idx).val := by rw [digest_bottom_leaf,hbytes]; exact hl
  have htreeWord : core.convert.num.FromU64U32.from tree = ⟨BitVec.ofNat 64 (Sphincs.treeOfIndex 0 idx).val⟩ := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromU64U32.from_val_eq]
    change tree.val = _ % 18446744073709551616
    rw [←htre,Nat.mod_eq_of_lt (by scalar_tac)]
  have hleafWord : core.convert.num.FromU32U8.from leaf = stepWord (Sphincs.leafOfIndex 0 idx).val := by
    apply UScalar.eq_of_val_eq
    rw [core.convert.num.FromU32U8.from_val_eq]
    change leaf.val = _ % 4294967296
    rw [←hleaf,Nat.mod_eq_of_lt (by scalar_tac)]
  rw [htreeWord]
  have hset := ContextFrame.set_tree_frame_spec address seed 0 (Sphincs.treeOfIndex 0 idx) haddress
  rw [show stepWord (0:Sphincs.Layer).val = 0#u32 from rfl] at hset
  step with hset as ⟨a0,ha0⟩
  let tail := RustParser.readSuffix 18#usize bytes
  have htail : tail.val = bytes.val.drop 18 := by simp only [tail,RustParser.readSuffix,Slice.from_val]; rfl
  have hroomF : 5544 ≤ tail.val.length := by rw [htail,List.length_drop,hsize]; decide
  have hinst : ForsForest.instanceFrame a0 seed idx := by
    simpa [ForsForest.instanceFrame,ForsForest.instanceHead,treePrefix,typedKeyHead,headBytes,
      List.take_append,List.take_of_length_le,List.append_assoc] using ha0
  have hcall := fors a0 tail d seed idx hroomF hinst
  rw [hbytes, ←hleafWord] at hcall
  step with hcall as ⟨fopt,afterF,readerF,hf,hframeF,hrF⟩
  cases fopt with
  | none => simp only [Option.map_none] at hf; contradiction
  | some f =>
    have hF : asBits f = Sphincs.Verification.forsRecover (m := Id) LeanVM.Semantics.keccakF1600
        (asBits seed) idx (Sphincs.digestForsLeaves d) sig.fields.forsOpening :=
      (Option.some.inj hf).trans (packed_fors sig tail.val (by rw [htail,packed_bytes]; simp [ForsForest.nativeBytes]) hroomF d seed idx)
    have hbase : readerF.val = bytes.val.drop 5562 := by rw [hrF,htail,List.drop_drop]
    have hprefixF : afterF.val.take 27 = treePrefix seed 0 (Sphincs.treeOfIndex 0 idx) := by
      simpa [ForsForest.instanceFrame,ForsForest.instanceHead,treePrefix,typedKeyHead,headBytes,
        List.take_append,List.take_of_length_le,List.append_assoc] using hframeF
    have hseedF := ContextFrame.tree_seed _ _ _ _ hprefixF
    have href : referenceRoot (publicKey key).fields (MessageHashBridge.asMessage message) sig.fields =
        (layerStep LeanVM.Semantics.keccakF1600 (asBits seed) idx sig.fields 0 (asBits f)).bind
          (fun x => (layerStep LeanVM.Semantics.keccakF1600 (asBits seed) idx sig.fields 1 x).bind
            (layerStep LeanVM.Semantics.keccakF1600 (asBits seed) idx sig.fields 2)) := reference_layers _ _ _ _ _ _ _ _ (congrArg Sphincs.PublicKeyFields.publicSeed (public_fields key)) hmsg rfl hF.symm
    rw [href]
    rw [bottom_height_eq]
    simp only [bind_ok]
    have hi0x : sourceIndex.val = idx.val / 2^(Sphincs.bitsBelowLayer 0) := by
      simpa [Sphincs.bitsBelowLayer] using hisrc
    have hbyte0 : readerF.val.map (fun b => UInt8.ofBitVec b.bv) = sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset 0) := by
      rw [hbase,show sig.bytes.toList = _ from packed_bytes bytes.val hsize,List.map_drop]
      rfl
    have hroom0 : 1300+18*Sphincs.layerHeight 0 ≤ readerF.val.length := by rw [hbase,List.length_drop,hsize]; decide
    have hcall0 := source_layer wots afterF readerF sourceIndex seed f 0 idx sig hi0x hbyte0 hroom0 hseedF
    rw [show stepWord (0:Sphincs.Layer).val = 0#u32 from rfl] at hcall0
    step with hcall0 as ⟨o1,a1,r1,n1,ho1,hs1,hn1,htail1⟩
    rw [←ho1]
    cases o1 with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    | some v1 =>
      have hr1 : r1.val = bytes.val.drop 7006 := by
        have h := htail1 (by rfl)
        rw [hbase,List.drop_drop] at h
        exact h
      simp only [Option.map_some, Option.bind_some]
      rw [middle_height_eq]
      simp only [bind_ok]
      have hi1x : n1.val = idx.val / 2^(Sphincs.bitsBelowLayer 1) := by
        exact hn1
      have hbyte1 : r1.val.map (fun b => UInt8.ofBitVec b.bv) = sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset 1) := by
        rw [hr1,show sig.bytes.toList = _ from packed_bytes bytes.val hsize,List.map_drop]
        rfl
      have hroom1 : 1300+18*Sphincs.layerHeight 1 ≤ r1.val.length := by rw [hr1,List.length_drop,hsize]; decide
      have hcall1 := source_layer wots a1 r1 n1 seed v1 1 idx sig hi1x hbyte1 hroom1 hs1
      rw [show stepWord (1:Sphincs.Layer).val = 1#u32 from rfl] at hcall1
      step with hcall1 as ⟨o2,a2,r2,n2,ho2,hs2,hn2,htail2⟩
      rw [←ho2]
      cases o2 with
      | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
      | some v2 =>
        have hr2 : r2.val = bytes.val.drop 8450 := by
          have h := htail2 (by rfl)
          rw [hr1,List.drop_drop] at h
          exact h
        simp only [Option.map_some, Option.bind_some]
        rw [top_height_eq]
        simp only [bind_ok]
        have hi2x : n2.val = idx.val / 2^(Sphincs.bitsBelowLayer 2) := by
          exact hn2
        have hbyte2 : r2.val.map (fun b => UInt8.ofBitVec b.bv) = sig.bytes.toList.drop (5562+Sphincs.layerSignatureOffset 2) := by
          rw [hr2,show sig.bytes.toList = _ from packed_bytes bytes.val hsize,List.map_drop]
          rfl
        have hroom2 : 1300+18*Sphincs.layerHeight 2 ≤ r2.val.length := by rw [hr2,List.length_drop,hsize]; decide
        have hcall2 := source_layer wots a2 r2 n2 seed v2 2 idx sig hi2x hbyte2 hroom2 hs2
        rw [show stepWord (2:Sphincs.Layer).val = 2#u32 from rfl] at hcall2
        step with hcall2 as ⟨o3,a3,r3,n3,ho3,hs3,hn3,htail3⟩
        rw [←ho3]
        cases o3 with
        | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        | some v3 =>
          have hr3 : r3.val = bytes.val.drop 9930 := by
            have h := htail3 (by rfl)
            rw [hr2,List.drop_drop] at h
            exact h
          have hempty : r3.val = [] := hr3.trans (List.drop_eq_nil_of_le (by omega))
          rw [RustParser.is_empty_eq]
          simp only [hempty,List.length_nil,decide_true,bind_ok,core.bool.Bool.then_some,WP.spec_ok]
          rfl

end RustCrypto.WholeVerifier

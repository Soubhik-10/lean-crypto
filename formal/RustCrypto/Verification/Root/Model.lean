module
public import RustCrypto.Verification.Model
public import RustCrypto.Verification.Index
public import RustCrypto.Verification.Layer.Model
public import RustCrypto.Verification.Api
public import RustCrypto.Hash.ContextFrame
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib RustCrypto.AddressBridge

/-- Public root recovery uses exactly these three full-size layer calls. -/
def LayerContract : Prop :=
  ∀ (address : Address) (reader : Slice U8) (source : U64) (seed node : Node) (l : Fin 3) (idx : Nat),
    source.val = idx / 2^(Sphincs.layerHeights.take l.val).sum →
    652+18*Sphincs.layerHeights.getD l.val 0 ≤ reader.val.length →
    address.val.take 18 = seed.val →
    lean_sphincs.verifier.recover_layer address reader source (stepWord l.val) (stepWord (Sphincs.layerHeights.getD l.val 0)) node ⦃ out =>
      out.1.map nativeNode = Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx l.val (nativeNode node)
        (LayerInput.signature (reader.val.take (652+18*Sphincs.layerHeights.getD l.val 0))) ∧
      out.2.1.val.take 18 = seed.val ∧ out.2.2.2.val = (Sphincs.position idx l.val).1 ∧
      (out.1.isSome → out.2.2.1.val = reader.val.drop (652+18*Sphincs.layerHeights.getD l.val 0)) ⦄

attribute [local irreducible] Sphincs.messageDigest Sphincs.forsPublicKeyFromSignature Sphincs.verifyLayer

theorem recover_root_using_layers (layers : LayerContract) (fors : ForsContract) : RootContract := by
  intro key message bytes hsize
  let seed := MessageHashBridge.keySeed key
  have hr : (18#usize).val ≤ bytes.val.length := by change 18 ≤ bytes.val.length; omega
  let rho := RustParser.readPrefix 18#usize bytes hr
  let tail := RustParser.readSuffix 18#usize bytes
  have htail : tail.val = bytes.val.drop 18 := by simp only [tail,RustParser.readSuffix,Slice.from_val]; rfl
  unfold lean_sphincs.verifier.recover_root
  simp only [lean_sphincs.signature.Reader.new, bind_ok, RustParser.take_success 18#usize bytes hr,
    core.option.Option.Insts.CoreOpsTry_traitTry.branch]
  step with MessageHashBridge.message_digest_statement_spec key message rho as ⟨digest,hd⟩
  let info := Implementation.digestFields (native digest).toList
  let idx := info.1
  step with MessageHashBridge.digest_index_spec digest as ⟨source,hs⟩
  rw [bottom_height_eq]
  simp only [bind_ok]
  have hix : source.val = idx / 2^(Sphincs.layerHeights.take (0 : Fin 3).val).sum := by simpa [idx,info] using hs
  have htake := LayerInput.take_layer_typed_spec source 0 idx hix
  rw [show (0 : Fin 3).val = 0 from rfl] at htake
  step with htake as ⟨leaf,tree,hl,ht⟩
  have hleaf : leaf = stepWord (Sphincs.position idx 0).2 := by
    apply UScalar.eq_of_val_eq
    exact hl.trans (Nat.mod_eq_of_lt (hl ▸ leaf.bv.isLt)).symm
  have htree : tree = (⟨BitVec.ofNat 64 (Sphincs.position idx 0).1⟩ : U64) := by
    apply UScalar.eq_of_val_eq
    exact ht.trans (Nat.mod_eq_of_lt (ht ▸ tree.bv.isLt)).symm
  step with ContextFrame.context_frame_spec key seed (by simp [seed,MessageHashBridge.keySeed]) as ⟨address,haddress⟩
  rw [htree,hleaf]
  have hset := ContextFrame.set_tree_frame_spec address seed 0 (Sphincs.position idx 0).1 haddress
  rw [show stepWord 0 = 0#u32 from rfl] at hset
  step with hset as ⟨a0,ha0⟩
  have hinst : ForsForest.instanceFrame a0 seed idx := by
    simpa [ForsForest.instanceFrame,ForsForest.instanceHead,typed_prefix,seed,idx,info] using ha0
  have hroomF : 3168 ≤ tail.val.length := by rw [htail,List.length_drop,hsize]; decide
  step with fors a0 tail digest seed idx hroomF hinst as ⟨fopt,afterF,readerF,hf,hframeF,hrF⟩
  cases fopt with
  | none => simp only [Option.map_none] at hf; contradiction
  | some f =>
    have hbase : readerF.val = bytes.val.drop 3186 := by rw [hrF,htail,List.drop_drop]
    have hseedF : afterF.val.take 18 = seed.val := by
      apply ContextFrame.tree_seed afterF seed 0 (Sphincs.position idx 0).1
      simpa [ForsForest.instanceFrame,ForsForest.instanceHead,typed_prefix,seed,idx,info] using hframeF
    have href : referenceRoot (native key).toList (native message).toList (LayerInput.signature bytes.val) =
        (Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 0 (nativeNode f) (LayerInput.signature ((bytes.val.drop 3186).take 742))).bind (fun x =>
        (Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 1 x (LayerInput.signature ((bytes.val.drop 3928).take 742))).bind (fun y =>
        Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 2 y (LayerInput.signature ((bytes.val.drop 4670).take 976)))) := by
      have hlast : (bytes.val.drop 4670).take 976 = bytes.val.drop 4670 := List.take_of_length_le (by simp [hsize])
      have heq := Option.some.inj hf
      unfold referenceRoot referenceRootWith
      simp only [ForsForest.canonicalRecover,ForsForest.nativeBytes] at heq
      simp only [idx,info,MessageHashBridge.asMessage,MessageHashBridge.keySeed,MessageHashBridge.keyRoot,
        nativeNode,native_list,Aeneas.Std.Array.from_val,RustParser.readPrefix,RustParser.readSuffix,Slice.from_val,
        LayerInput.signature,seed,show (18#usize).val = 18 from rfl,List.map_drop,List.map_take,List.drop_drop,hlast] at hd heq ⊢
      rw [← hd]
      rw [heq]
      rfl
    change WP.spec _ (fun out : Option Node => out.map nativeNode = referenceRoot (native key).toList (native message).toList (LayerInput.signature bytes.val))
    rw [href]
    have hix0 : source.val = idx / 2^(Sphincs.layerHeights.take 0).sum := hix
    have hcap0 : 652+18*Sphincs.layerHeights.getD 0 0 ≤ readerF.val.length := by rw [hbase,List.length_drop,hsize]; decide
    have hcall0 := layers afterF readerF source seed f 0 idx hix0 hcap0 hseedF
    rw [show stepWord (0 : Fin 3).val = 0#u32 from rfl, show (0 : Fin 3).val = 0 from rfl] at hcall0
    step with hcall0 as ⟨o1,a1,r1,n1,ho1,hs1,hn1,hd1⟩
    rw [hbase] at ho1
    change o1.map nativeNode = Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 0 (nativeNode f) (LayerInput.signature ((bytes.val.drop 3186).take 742)) at ho1
    rw [← ho1]
    cases o1 with
    | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
    | some v1 =>
        have hr1 : r1.val = bytes.val.drop 3928 := by
          have h := hd1 (by rfl)
          rw [hbase,List.drop_drop] at h
          exact h
        simp only [Option.map_some, Option.bind_some]
        rw [middle_height_eq]
        simp only [bind_ok]
        have hix1 : n1.val = idx / 2^(Sphincs.layerHeights.take 1).sum := by
          simpa [idx,info,Sphincs.position,Sphincs.layerHeights] using hn1
        have hcap1 : 652+18*Sphincs.layerHeights.getD 1 0 ≤ r1.val.length := by rw [hr1,List.length_drop,hsize]; decide
        have hcall1 := layers a1 r1 n1 seed v1 1 idx hix1 hcap1 hs1
        rw [show stepWord (1 : Fin 3).val = 1#u32 from rfl, show (1 : Fin 3).val = 1 from rfl] at hcall1
        step with hcall1 as ⟨o2,a2,r2,n2,ho2,hs2,hn2,hd2⟩
        rw [hr1] at ho2
        change o2.map nativeNode = Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 1 (nativeNode v1) (LayerInput.signature ((bytes.val.drop 3928).take 742)) at ho2
        rw [← ho2]
        cases o2 with
        | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
        | some v2 =>
            have hr2 : r2.val = bytes.val.drop 4670 := by
              have h := hd2 (by rfl)
              rw [hr1,List.drop_drop] at h
              exact h
            simp only [Option.map_some, Option.bind_some]
            rw [top_height_eq]
            simp only [bind_ok]
            have hix2 : n2.val = idx / 2^(Sphincs.layerHeights.take 2).sum := by
              simpa [idx,info,Sphincs.position,Sphincs.layerHeights,Nat.div_div_eq_div_mul] using hn2
            have hcap2 : 652+18*Sphincs.layerHeights.getD 2 0 ≤ r2.val.length := by rw [hr2,List.length_drop,hsize]; decide
            have hcall2 := layers a2 r2 n2 seed v2 2 idx hix2 hcap2 hs2
            rw [show stepWord (2 : Fin 3).val = 2#u32 from rfl, show (2 : Fin 3).val = 2 from rfl] at hcall2
            step with hcall2 as ⟨o3,a3,r3,n3,ho3,hs3,hn3,hd3⟩
            rw [hr2] at ho3
            change o3.map nativeNode = Sphincs.verifyLayer (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) idx 2 (nativeNode v2) (LayerInput.signature ((bytes.val.drop 4670).take 976)) at ho3
            rw [← ho3]
            cases o3 with
            | none => simp [core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual, WP.spec_ok]
            | some v3 =>
                have hr3 : r3.val = bytes.val.drop 5646 := by
                  have h := hd3 (by rfl)
                  rw [hr2,List.drop_drop] at h
                  exact h
                have hempty : r3.val = [] := hr3.trans (List.drop_eq_nil_of_le (by omega))
                rw [RustParser.is_empty_eq]
                simp only [hempty,List.length_nil,decide_true,bind_ok,core.bool.Bool.then_some,WP.spec_ok,ite_true]

theorem recover_root_with_backends (wots : WotsRecover.ChainsContract) (fors : ForsContract) : RootContract := by
  apply recover_root_using_layers _ fors
  intro address reader source seed node l idx hi hr hs
  apply WP.spec_mono (LayerInput.recover_layer_with_backend wots address reader source seed node l idx hi hr hs)
  rintro out ⟨hout,hframe,hnext,hreader⟩
  exact ⟨hout,ContextFrame.tree_seed _ _ _ _ hframe,hnext,hreader⟩

end RustCrypto.WholeVerifier

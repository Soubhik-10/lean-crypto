module
public import RustCrypto.Wots.Batch.PublicLeafRounds
public import RustCrypto.Hash.Batch.AppendNodes
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsBatchLeaf
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.TweakableBridge RustCrypto.AddressBridge
open Implementation.Shake256 (Reader)
open RustCrypto.BatchNodes (width)

@[step] private theorem clone_lanes (address : Address) :
    core.array.from_fn width lean_sphincs.wots.public_leaf.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext address
      ⦃ out => ∀ j < width.val, out[j]! = address ⦄ := by
  apply core.array.from_fn.spec_stateless_getElem! _ _ _ (fun _ (value : Address) => value = address)
  intro j hj
  change lean_sphincs.wots.public_leaf.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut address j ⦃ out => out.1 = address ∧ out.2 = address ⦄
  unfold lean_sphincs.wots.public_leaf.closure.Insts.CoreOpsFunctionFnMutTupleUsizeHashContext.call_mut
  unfold lean_sphincs.hash.HashContext.Insts.CoreCloneClone.clone
  step*

private theorem group_bytes (vs : Values) (ends : Fin 36 → Sphincs.Bytes) (start : Nat)
    (hb : start+width.val ≤ 36)
    (hv : ∀ j (hj : j < width.val), nativeNode (vs[j]!) = ends ⟨start+j,by omega⟩) :
    (vs.val.flatMap (fun x => x.val)).map (fun b => UInt8.ofBitVec b.bv) =
      (((List.ofFn ends).drop start).take width.val).flatten := by
  have hl : vs.val.map nativeNode = ((List.ofFn ends).drop start).take width.val := by
    apply List.ext_getElem
    · simp only [List.length_map,List.length_take,List.length_drop,List.length_ofFn,vs.property]
      omega
    · intro j hl hr
      have hj : j < width.val := by simpa only [List.length_map,vs.property] using hl
      have h := hv j hj
      rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos vs.val j (by simpa only [vs.property] using hj)] at h
      simpa only [List.getElem_map,List.getElem_take,List.getElem_drop,List.getElem_ofFn] using h
  rw [←hl,←List.flatMap_def,List.map_flatMap]
  rfl

private theorem collect (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer tree leaf : Nat)
    (pk : Address) (ends : List U8) (addrs : Addresses)
    (hframe : pk.val.take 27 = treePrefix seed layer tree)
    (ha : ∀ j < width.val, (addrs[j]!).val.take 32 = chainHead seed layer tree leaf) :
    let r := WotsSource.chainReader pk secret (stepWord leaf)
    lean_sphincs.wots.public_leaf_loop0 ends r addrs 0#usize ⦃ out =>
      out.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        (List.ofFn (leafEnd (nativeNode seed) (native secret).toList layer tree leaf)).flatten ⦄ := by
  intro r
  let nodes := leafEnd (nativeNode seed) (native secret).toList layer tree leaf
  let initialBytes := ends.map (fun b => UInt8.ofBitVec b.bv)
  unfold lean_sphincs.wots.public_leaf_loop0
  apply loop.spec_decr_nat (fun s : List U8 × Reader × Addresses × Usize => 36-s.2.2.2.val)
    (fun s => s.2.2.2.val ≤ 36 ∧ s.2.2.2.val % width.val = 0 ∧
      s.2.1 = {r with offset := 18*s.2.2.2.val} ∧
      (∀ j < width.val, (s.2.2.1[j]!).val.take 32 = chainHead seed layer tree leaf) ∧
      s.1.map (fun b => UInt8.ofBitVec b.bv) = initialBytes ++ ((List.ofFn nodes).take s.2.2.2.val).flatten)
  · rintro ⟨buf,reader,contexts,k⟩ ⟨hb,hm,hr,haa,hbuf⟩
    dsimp only at hb hm hr haa hbuf
    by_cases hk : k.val < 36
    · have hw : width.val = 2 ∨ width.val = 4 := by decide
      have bound (w j : Nat) (hw : w = 2 ∨ w = 4) (hj : j < 36) (hm : j % w = 0) : j+w ≤ 36 := by
        rcases hw with rfl|rfl <;> omega
      have hroom := bound width.val k.val hw hk hm
      have hp : 0 < width.val := by decide
      have hrun : k < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      simp only [lean_sphincs.wots.public_leaf_loop0.body,ite_eq_left hrun,
        alloy_primitives.bits.fixed.FixedBytes.ZERO,bind_ok]
      step with read_secrets reader _ as ⟨reader',vs,hr',hv⟩
      let starts := fun j => (Sphincs.wotsSecrets (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed)
        (native secret).toList layer tree leaf).getD (k.val+j) []
      have hstart (j : Nat) (hj : j < width.val) : nativeNode (vs[j]!) = starts j := by
        have hs := WotsSource.streamNode_otsSecrets layer tree leaf ⟨k.val+j,by omega⟩ pk seed secret hframe
        rw [hv j hj,hr]
        simpa only [r,Nat.mul_add] using hs
      step with rounds seed layer tree leaf starts k contexts vs hk haa hstart as ⟨contexts',vs',ha',hv'⟩
      step with AppendNodes.append_nodes_spec vs' buf as ⟨buf',hbuf'⟩
      rw [show lean_sphincs.hash.batch.WIDTH = width from by simp [lean_sphincs.hash.batch.WIDTH,width]]
      step as ⟨k',hk'⟩
      change k'.val = k.val + width.val at hk'
      refine ⟨by omega,?_,?_,ha',?_,?_⟩
      · rw [hk',Nat.add_mod_right,hm]
      · rw [hr',hr,hk']
        simp only [Nat.mul_add]
        rfl
      · rw [hbuf',List.map_append,hbuf,hk',List.take_add,List.flatten_append,List.append_assoc]
        rw [group_bytes vs' nodes k.val hroom (fun j hj => hv' j hj)]
      · omega
    · have hstop : ¬ k < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      have he : k.val = 36 := by omega
      simp only [lean_sphincs.wots.public_leaf_loop0.body,ite_eq_right hstop,WP.spec_ok]
      simpa only [he,List.take_of_length_le (by rw [List.length_ofFn] : (List.ofFn nodes).length ≤ 36)] using hbuf
  · dsimp only
    refine ⟨by decide,by decide,?_,ha,?_⟩
    · exact (reader_zero r (by simp only [r,WotsSource.chainReader,Implementation.Shake256.finalize])).symm
    · simp [initialBytes]

end RustCrypto.WotsBatchLeaf

namespace RustCrypto.WotsSource
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.WotsBatchLeaf RustCrypto.TweakableBridge

@[step] theorem public_leaf_spec (layer tree leaf : Nat) (address : Address) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (hframe : address.val.take 27 = treePrefix seed layer tree) :
    lean_sphincs.wots.public_leaf address secret (stepWord leaf) ⦃ out =>
      nativeNode out.1 = Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600
        (nativeNode seed) (AddressBridge.native secret).toList layer tree leaf ∧
      out.2.val.take 27 = address.val.take 27 ⦄ := by
  unfold lean_sphincs.wots.public_leaf
  simp only [lean_sphincs.wots.WOTS_PUBLIC_KEY,alloy_primitives.utils.Keccak256.finalize]
  step with domain_spec as ⟨pk,hpk⟩
  have hp : pk.val.take 40 = typedKeyHead seed layer tree leaf Sphincs.AddressType.wotsPublicKey 0 0 := by
    rw [hpk]
    exact domain_typed_head address seed layer tree leaf Sphincs.AddressType.wotsPublicKey hframe
  have hp27 : pk.val.take 27 = treePrefix seed layer tree := by
    simpa only [List.take_take,show min 27 40 = 27 by decide,typed_prefix] using congrArg (List.take 27) hp
  step with RustCrypto.accumulator_spec as ⟨buf,hbuf⟩
  step with chain_secrets_spec as ⟨r,base,hr,hbase⟩
  have hhead : base.val.take 32 = chainHead seed layer tree leaf := by
    rw [hbase]
    exact chain_setup_head pk seed layer tree leaf hp27
  step with WotsBatchLeaf.clone_lanes base as ⟨contexts,ha⟩
  rw [hr]
  step with WotsBatchLeaf.collect seed secret layer tree leaf pk buf contexts hp27 (by
    intro j hj; rw [ha j hj]; exact hhead) as ⟨out,hout⟩
  step with RustCrypto.truncate_spec as ⟨node,hn⟩
  constructor
  · rw [nativeNode,AddressBridge.native_list,hn]
    apply finish_leaf seed secret layer tree leaf out
    rw [hout,hbuf,hp,key_head_native]
  · have hh := congrArg (List.take 27) hhead
    simpa only [chainHead,List.take_take,show min 27 32 = 27 by decide,typed_prefix,hframe] using hh

end RustCrypto.WotsSource

namespace RustCrypto.WotsEthlib
export RustCrypto.WotsSource (public_leaf_spec)
alias public_leaf_statement := RustCrypto.WotsSource.public_leaf_spec
end RustCrypto.WotsEthlib

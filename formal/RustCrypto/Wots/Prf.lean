module
public import RustCrypto.Wots.Source
public import RustCrypto.Wots.Ethlib
public import RustCrypto.Hash.DomainFrame
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain RustCrypto.WotsEthlib RustCrypto.AddressBridge RustCrypto.TweakableBridge
set_option maxHeartbeats 300000

private theorem prf_prefix (address : Address) (pair : U32) :
    (prfAddress address pair).val.take 40 =
      address.val.take 27 ++ [5#u8] ++ (core.num.U32.to_be_bytes pair).val ++ List.replicate 8 0#u8 := by
  have hz : (core.num.U32.to_be_bytes 0#u32).val = List.replicate 4 0#u8 := by decide +kernel
  have hc : UScalar.cast .U8 5#u32 = 5#u8 := by decide +kernel
  simp [prfAddress, positioned, domain, List.set_eq_take_append_cons_drop, List.setSlice!,
    List.take_append, List.drop_append, List.append_assoc, List.take_of_length_le,
    List.drop_of_length_le, hc, hz]

/-- Each 18-byte read in the public leaf loop is the corresponding beta.3 WOTS chain start. -/
theorem streamNode_otsSecrets (layer tree leaf : Nat) (i : Fin 36) (address : Address)
    (publicSeed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (hframe : address.val.take 27 = treePrefix publicSeed layer tree) :
    let r := chainReader address secret (stepWord leaf)
    nativeNode (streamNode {r with offset := 18 * i.val}) =
      (Sphincs.wotsSecrets (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode publicSeed) (native secret).toList
        layer tree leaf).getD i.val [] := by
  let pair := stepWord leaf
  have haddr : (prfAddress address pair).val.take 40 =
      typedKeyHead publicSeed layer tree leaf Sphincs.AddressType.wotsPrf 0 0 := by
    rw [prf_prefix,hframe]
    simp [typedKeyHead,treePrefix,headBytes,Sphincs.AddressType.wotsPrf,stepWord,pair,List.append_assoc]
    decide +kernel
  have hinput : (chainReader address secret pair).input = (nativeNode publicSeed) ++
      Sphincs.address layer tree Sphincs.AddressType.wotsPrf leaf ++ (native secret).toList := by
    dsimp only [chainReader, Implementation.Shake256.finalize]
    rw [List.map_append,haddr,key_head_native,native_list]
    rfl
  dsimp only
  rw [nativeNode,native_list,streamNode,Aeneas.Std.Array.from_val]
  change ((Implementation.Shake256.read LeanVM.Semantics.keccakF1600
    ⟨(chainReader address secret pair).input,18*i.val⟩ 18).1.map
    (fun b => (⟨b.toBitVec⟩ : U8))).map (fun b => UInt8.ofBitVec b.bv) = _
  rw [hinput]
  simpa only [List.map_map,Function.comp_def,UInt8.ofBitVec_toBitVec,List.map_id_fun',id_eq,Sphincs.wotsSecrets,Sphincs.chainCount] using
    Implementation.Shake256.read_secret LeanVM.Semantics.keccakF1600 (nativeNode publicSeed) (native secret).toList
      (Sphincs.address layer tree Sphincs.AddressType.wotsPrf leaf) 36 i

end RustCrypto.WotsSource

namespace RustCrypto.WotsEthlib

open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge

theorem chain_setup_head (initial : Address) (seed : Node) (layer tree leaf : Nat)
    (hp : initial.val.take 27 = treePrefix seed layer tree) :
    (WotsSource.domain (WotsSource.prfAddress initial (stepWord leaf)) 0#u32 (stepWord leaf)).val.take 32 =
      chainHead seed layer tree leaf := by
  simp [WotsSource.prfAddress,WotsSource.domain,positioned,chainHead,typedKeyHead,
    headBytes,List.set_eq_take_append_cons_drop,List.setSlice!,List.take_append,
    List.drop_append,List.take_of_length_le,List.append_assoc,hp,treePrefix,Sphincs.AddressType.chain]
  decide +kernel

theorem reader_zero (r : Implementation.Shake256.Reader) (h : r.offset = 0) :
    {r with offset := 18*0} = r := by cases r; simp_all

theorem secrets_length (P S : Sphincs.Bytes) (layer tree leaf : Nat) :
    (Sphincs.wotsSecrets (m := Id) LeanVM.Semantics.keccakF1600 P S layer tree leaf).length = 36 := by
  let addr := Sphincs.address layer tree Sphincs.AddressType.wotsPrf leaf
  have hs := Implementation.Shake256.read_length LeanVM.Semantics.keccakF1600
    (Implementation.Shake256.finalize (P ++ addr ++ S)) (36*18)
  simp only [Implementation.Shake256.read,Implementation.Shake256.finalize,Nat.zero_add,List.drop_zero] at hs
  simp only [Sphincs.wotsSecrets,Sphincs.secrets,Sphincs.chunks,Sphincs.shake,Functor.map,
    Sphincs.valueBytes,Sphincs.chainCount,List.length_map,List.length_range]
  rw [show (HashSig.OverPermutation.shake256 (m := Id) LeanVM.Semantics.keccakF1600
    (P ++ addr ++ S) (36*18)).length = 36*18 from hs]

theorem key_values (P S : Sphincs.Bytes) (layer tree leaf : Nat) (stop : Nat → Nat) :
    let starts := Sphincs.wotsSecrets (m := Id) LeanVM.Semantics.keccakF1600 P S layer tree leaf
    (starts.zipIdx.mapM (m := Id) fun (x,i) => Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600
      P layer tree leaf i x 0 (stop i)) =
    List.ofFn (n := 36) (fun i => Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P layer tree leaf
      i.val (starts.getD i.val []) 0 (stop i.val)) := by
  intro starts
  have hs : starts.length = 36 := secrets_length P S layer tree leaf
  rw [show (starts.zipIdx.mapM (m := Id) fun (x,i) => Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P
    layer tree leaf i x 0 (stop i)) = _ from List.idRun_mapM]
  apply List.ext_getElem
  · simp [hs]
  · intro i hi hj
    simp only [List.getElem_map,List.getElem_zipIdx,Nat.zero_add,List.getElem_ofFn,Id.run]
    rw [List.getElem_eq_getD []]

def signedNode (P S : Sphincs.Bytes) (layer tree leaf : Nat) (stop : Nat → Nat) (i : Fin 36) : Sphincs.Bytes :=
  Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 P layer tree leaf i.val
    ((Sphincs.wotsSecrets (m := Id) LeanVM.Semantics.keccakF1600 P S layer tree leaf).getD i.val []) 0 (stop i.val)

def leafEnd (P S : Sphincs.Bytes) (layer tree leaf : Nat) : Fin 36 → Sphincs.Bytes :=
  signedNode P S layer tree leaf (fun _ => 15)

theorem finish_leaf (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (layer tree leaf : Nat)
    (input : List U8) (hinput : input.map (fun b => UInt8.ofBitVec b.bv) =
      nativeNode seed ++ Sphincs.address layer tree Sphincs.AddressType.wotsPublicKey leaf ++
        (List.ofFn (leafEnd (nativeNode seed) (native secret).toList layer tree leaf)).flatten) :
    ((RustCrypto.digest input).val.take 18).map (fun b => UInt8.ofBitVec b.bv) =
      Sphincs.wotsPublicKey (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) (native secret).toList
        layer tree leaf := by
  rw [RustCrypto.TweakableBridge.truncated_digest,hinput]
  unfold Sphincs.wotsPublicKey
  dsimp only [Bind.bind]
  rw [key_values (nativeNode seed) (native secret).toList layer tree leaf (fun _ => Sphincs.chainLength-1)]
  rfl

def endBytes (ends : Fin 36 → Sphincs.Bytes) (start fuel : Nat) :=
  (((List.ofFn ends).drop start).take fuel).flatten

theorem endBytes_succ (values : Fin 36 → Sphincs.Bytes) (start fuel : Nat) (h : start < 36) :
    endBytes values start (fuel+1) = values ⟨start,h⟩ ++ endBytes values (start+1) fuel := by
  unfold endBytes
  rw [List.drop_eq_getElem_cons (by simpa using h)]
  simp only [List.take_succ_cons,List.getElem_ofFn,List.flatten_cons]

end RustCrypto.WotsEthlib

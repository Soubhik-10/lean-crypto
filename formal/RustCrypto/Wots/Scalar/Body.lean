module
public import RustCrypto.Wots.Recovery.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib RustCrypto.TweakableBridge

@[step] theorem scalar_body_spec (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : List Nat) (seed : Node) (layer tree leaf : Nat) (index : Usize) (hi : index.val < 36) (hr : 18 ≤ reader.val.length)
    (hdigits : digitRelation digits word) (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    let idx : Fin 36 := ⟨index.val,hi⟩
    lean_sphincs.wots.recover_chains_loop.body digits address reader ends index ⦃ out =>
      match out with
      | .cont (nextAddress, nextReader, nextEnds, j) =>
        j.val = index.val+1 ∧ nextReader.val = reader.val.drop 18 ∧
        nextAddress.val.take 32 = address.val.take 32 ∧
        nextEnds.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
          (Sphincs.chain (m := Id) LeanVM.Semantics.keccakF1600 (nativeNode seed) layer tree leaf idx.val
            (nativeNode (RustParser.readPrefix 18#usize reader hr)) (word.getD idx.val 0) 15).run
      | .done _ => False ⦄ := by
  dsimp only
  unfold lean_sphincs.wots.recover_chains_loop.body
  have hrun : index < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
  rw [ite_eq_left hrun, RustParser.take_success 18#usize reader hr]
  simp only [Aeneas.Std.uncurry, bind_ok, core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    alloy_primitives.bits.fixed.FixedBytes.new, lean_sphincs.params.CHAIN_END]
  step as ⟨chain,hchain⟩
  step as ⟨digit,hdigit⟩
  have hc : chain = stepWord index.val := by
    apply UScalar.eq_of_val_eq
    change chain.val = index.val % 4294967296
    rw [Nat.mod_eq_of_lt (by omega)]
    scalar_tac
  have hd : digit = digits[index.val]! := by
    rw [Aeneas.Std.Array.getElem!_Nat_eq, getElem!_pos _ index.val (by scalar_tac)]
    exact hdigit
  rw [hc, hd]
  let idx : Fin 36 := ⟨index.val, hi⟩
  step with walk_end_spec address seed layer tree leaf idx (digits[index.val]!)
    (RustParser.readPrefix 18#usize reader hr) hhead as ⟨root,nextAddress,hroot,hnext⟩
  simp only [alloy_primitives.utils.Keccak256.update,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref, Aeneas.Std.Array.to_slice]
  step as ⟨j,hj⟩
  refine ⟨hj, by simp [RustParser.readSuffix], hnext, ?_⟩
  rw [hdigits idx] at hroot
  rw [←hroot]
  simp [nativeNode,Slice.from_val,Id.run]
end RustCrypto.WotsRecover

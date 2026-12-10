module
public import RustCrypto.Wots.Avx2.ChainsShort
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsRecover

@[step] theorem avx2_chains_total_spec (address : Address) (reader : Slice U8) (ends : List U8)
    (digits : Digits) (word : Sphincs.Encoding) (seed : Node) (layer : Sphincs.Layer)
    (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex) (hdigits : digitRelation digits word)
    (ha : chainFrame address seed layer tree leaf) :
    lean_sphincs.wots.recover_chains address reader digits ends ⦃ out =>
      out.1 = (if 1296 ≤ reader.val.length then some () else none) ∧ chainFrame out.2.1 seed layer tree leaf ∧
      out.2.2.1.val = reader.val.drop (18*min 72 (reader.val.length/18)) ∧
      (1296 ≤ reader.val.length → out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) =
        ends.map (fun b => UInt8.ofBitVec b.bv) ++ Sphincs.digestsPayload (endVector reader.val word seed layer tree leaf)) ⦄ := by
  unfold lean_sphincs.wots.recover_chains
  step with clone_array_spec address as ⟨aa,hcopy⟩
  have has (j : Nat) (hj : j < 4) : chainFrame (aa[j]!) seed layer tree leaf := hcopy j hj ▸ ha
  step with chains_loop_spec address reader ends aa digits word seed layer tree leaf hdigits ha has as ⟨o,a,r,e,ho,ha,hr,he⟩
  exact ⟨ho,ha,hr,he⟩
end RustCrypto.WotsAvx2

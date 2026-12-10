module
public import RustCrypto.Wots.Scalar.Short
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.WotsEthlib

@[step] theorem scalar_chains_total_spec (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : Sphincs.Encoding) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (hdigits : digitRelation digits word)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) :
    let count := min 72 (reader.val.length / 18)
    lean_sphincs.wots.recover_chains address reader digits ends ⦃ out =>
      out.1 = (if count = 72 then some () else none) ∧ out.2.1.val.take 32 = address.val.take 32 ∧
      out.2.2.1.val = reader.val.drop (18*count) ∧
      out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endsBefore (endVector reader.val word seed layer tree leaf) count ⦄ := by
  unfold lean_sphincs.wots.recover_chains
  step with scalar_loop_spec address reader ends digits word seed layer tree leaf hdigits hhead
  exact ⟨by assumption, by assumption, by assumption, by assumption⟩

end RustCrypto.WotsRecover

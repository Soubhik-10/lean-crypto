module
public import RustCrypto.Wots.Avx2.ChainsLoop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsRecover

@[step] theorem chains_short_loop_spec (address : Address) (reader : Slice U8) (ends : List U8)
    (addresses : Aeneas.Std.Array Address 4#usize) (digits : Digits) (word : Sphincs.Encoding)
    (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex) (leaf : Sphincs.TreeLeafIndex)
    (hshort : reader.val.length < 1296) (hdigits : digitRelation digits word)
    (ha : chainFrame address seed layer tree leaf) (has : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_chains_loop0 address reader digits ends addresses 0#usize ⦃ out =>
      out.1 = none ∧ chainFrame out.2.1 seed layer tree leaf ∧ out.2.2.1.val = reader.val.drop (18*(reader.val.length/18)) ⦄ := by
  apply WP.spec_mono (chains_loop_spec address reader ends addresses digits word seed layer tree leaf hdigits ha has)
  rintro out ⟨ho,ha',hr,_⟩
  exact ⟨by simpa only [ite_eq_right (Nat.not_le_of_lt hshort)] using ho, ha',
    by simpa only [Nat.min_eq_right (show reader.val.length/18 ≤ 72 by omega)] using hr⟩
end RustCrypto.WotsAvx2

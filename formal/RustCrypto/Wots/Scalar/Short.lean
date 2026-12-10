module
public import RustCrypto.Wots.Scalar.Loop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsRecover
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

@[step] theorem scalar_body_short_spec (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (index : Usize) (hindex : index.val < 72) (hreader : reader.val.length < 18) :
    lean_sphincs.wots.recover_chains_loop.body digits address reader ends index ⦃ out =>
      out = .done (none,address,reader,ends) ⦄ := by
  unfold lean_sphincs.wots.recover_chains_loop.body
  have hrun : index < lean_sphincs.params.WOTS_CHAINS := by
    simp only [lean_sphincs.params.WOTS_CHAINS]
    scalar_tac
  simp only [ite_eq_left hrun]
  rw [RustParser.take_failure 18#usize reader hreader]
  simp only [Aeneas.Std.uncurry,bind_ok,core.option.Option.Insts.CoreOpsTry_traitTry.branch,
    core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual,WP.spec_ok]

@[step] theorem scalar_short_loop_spec (address : Address) (reader : Slice U8) (ends : List U8) (digits : Digits)
    (word : Sphincs.Encoding) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (hdigits : digitRelation digits word)
    (hhead : address.val.take 32 = chainHead seed layer tree leaf) (hshort : reader.val.length < 1296) :
    lean_sphincs.wots.recover_chains_loop address reader digits ends 0#usize ⦃ out =>
      out.1 = none ∧ out.2.2.1.val = reader.val.drop (18 * (reader.val.length / 18)) ⦄ := by
  apply WP.spec_mono (scalar_loop_spec address reader ends digits word seed layer tree leaf hdigits hhead)
  rintro out ⟨hresult, _, hreader, _⟩
  have hcount : reader.val.length / 18 < 72 := by omega
  simp only [Nat.min_eq_right (Nat.le_of_lt hcount), ite_eq_right (Nat.ne_of_lt hcount)] at hresult hreader
  exact ⟨hresult, hreader⟩

end RustCrypto.WotsRecover

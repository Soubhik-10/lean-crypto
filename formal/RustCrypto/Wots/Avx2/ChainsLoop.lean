module
public import RustCrypto.Wots.Avx2.ChainsBody
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.WotsChain RustCrypto.WotsRecover
set_option maxHeartbeats 500000

/-- The loop advances by the number of live chains, including the eight in the final window. -/
@[step] theorem chains_loop_spec (address : Address) (reader : Slice U8) (ends : List U8)
    (addresses : Aeneas.Std.Array Address 4#usize) (digits : Digits)
    (word : Sphincs.Encoding) (seed : Node) (layer : Sphincs.Layer) (tree : Sphincs.TreeIndex)
    (leaf : Sphincs.TreeLeafIndex) (hdigits : digitRelation digits word)
    (ha : chainFrame address seed layer tree leaf)
    (has : ∀ j < 4, chainFrame (addresses[j]!) seed layer tree leaf) :
    lean_sphincs.wots.recover_chains_loop0 address reader digits ends addresses 0#usize ⦃ out =>
      out.1 = (if 1296 ≤ reader.val.length then some () else none) ∧ chainFrame out.2.1 seed layer tree leaf ∧
      out.2.2.1.val = reader.val.drop (18*min 72 (reader.val.length/18)) ∧
      (1296 ≤ reader.val.length → out.2.2.2.map (fun b => UInt8.ofBitVec b.bv) =
        ends.map (fun b => UInt8.ofBitVec b.bv) ++ Sphincs.digestsPayload (endVector reader.val word seed layer tree leaf)) ⦄ := by
  let roots := endVector reader.val word seed layer tree leaf
  unfold lean_sphincs.wots.recover_chains_loop0
  apply loop.spec_decr_nat
    (fun s : Address × Slice U8 × List U8 × Aeneas.Std.Array Address 4#usize × Usize => 72-s.2.2.2.2.val)
    (fun s => s.2.2.2.2.val ≤ 72 ∧ 18*s.2.2.2.2.val ≤ reader.val.length ∧
      chainFrame s.1 seed layer tree leaf ∧ (∀ j < 4, chainFrame (s.2.2.2.1[j]!) seed layer tree leaf) ∧
      s.2.1.val = reader.val.drop (18*s.2.2.2.2.val) ∧
      s.2.2.1.map (fun b => UInt8.ofBitVec b.bv) = ends.map (fun b => UInt8.ofBitVec b.bv) ++
        endsBefore roots s.2.2.2.2.val)
  · rintro ⟨a,r,e,aa,i⟩ ⟨hi,hlen,ha',has',hr,he⟩
    dsimp only at hi hlen ha' has' hr he
    by_cases hrun : i.val < 72
    · apply WP.spec_mono (chains_body_spec a r e aa digits word i reader.val (ends.map (fun b => UInt8.ofBitVec b.bv))
        seed layer tree leaf hrun hlen hr he hdigits ha' has')
      intro out hout
      cases out with
      | done state =>
        rcases state with ⟨o,a',r',e'⟩
        rcases hout with ⟨rfl,rfl,hs,hr'⟩
        exact ⟨by simp [Nat.not_le_of_lt hs], ha', hr', fun h => False.elim ((Nat.not_le_of_lt hs) h)⟩
      | cont state =>
        rcases state with ⟨a',r',e',aa',n⟩
        rcases hout with ⟨hn,hn',hlen',ha'',has'',hr',he'⟩
        exact ⟨⟨hn',hlen',ha'',has'',hr',he'⟩, by dsimp only; omega⟩
    · have hdone : i.val = 72 := by omega
      have hroom : 1296 ≤ reader.val.length := by omega
      have hcount : min 72 (reader.val.length/18) = i.val := by omega
      have hstop : ¬ i < lean_sphincs.params.WOTS_CHAINS := by simp only [lean_sphincs.params.WOTS_CHAINS]; scalar_tac
      simp only [lean_sphincs.wots.recover_chains_loop0.body, ite_eq_right hstop, WP.spec_ok,
        ite_eq_left hroom, hcount, true_and]
      exact ⟨ha', hr, fun _ => by simpa only [hdone, ends_full] using he⟩
  · exact ⟨by change 0 ≤ 72; decide, by simp, ha, has, by simp, by simp [endsBefore]; rfl⟩
end RustCrypto.WotsAvx2

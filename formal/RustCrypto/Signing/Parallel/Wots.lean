module
public import RustCrypto.Signing.Full.Wots
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelWots
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- The parallel worker's chain loop is the same extracted source computation as scalar signing. -/
theorem chains_loop_eq (address : Address) (secret : Aeneas.Std.Array U8 32#usize)
    (pair : U32) (digits : Aeneas.Std.Array U8 64#usize) (output : Slice U8) (chain : Usize) :
    lean_sphincs.signing_tasks.wots_chains_loop address secret pair digits output chain =
      lean_sphincs.wots.sign_loop address secret pair output digits chain := by
  rfl

@[step] theorem chains_loop_spec (address : Address) (secret : Aeneas.Std.Array U8 32#usize)
    (pair : U32) (digits : Aeneas.Std.Array U8 64#usize) (output : Slice U8) (chain : Usize)
    (hout : 1028 ≤ output.val.length) :
    lean_sphincs.signing_tasks.wots_chains_loop address secret pair digits output chain ⦃ out =>
      (out.1,out.2.val) = WotsSignSource.signCollect secret pair digits (64-chain.val) chain.val address output.val ⦄ := by
  rw [chains_loop_eq]
  exact WotsSignSource.loop_spec address secret pair digits output chain hout

/-- The worker writes the supplied counter and all 64 chain values in scalar-signature order. -/
@[step] theorem wots_chains_spec (address : Address) (secret : Aeneas.Std.Array U8 32#usize)
    (pair : U32) (digits : Aeneas.Std.Array U8 64#usize) (counter : U32) (output : Slice U8)
    (hout : 1028 ≤ output.val.length) :
    lean_sphincs.signing_tasks.wots_chains address secret pair digits counter output ⦃ out =>
      (out.1,out.2.val) = WotsSignSource.signCollect secret pair digits 64 0 address
        (output.val.setSlice! 0 (core.num.U32.to_be_bytes counter).val) ⦄ := by
  unfold lean_sphincs.signing_tasks.wots_chains
  step as ⟨header,restore,hheader,hheaderLength,hrestore⟩
  step as ⟨counterBytes,hcounterBytes⟩
  step as ⟨counterSlice,hcounterSlice⟩
  step as ⟨written,hwrite⟩
  have houtputLength : 1028 ≤ (restore written).val.length := by
    rw [hrestore,hwrite]
    simpa only [List.length_setSlice!] using hout
  step with chains_loop_spec address secret pair digits (restore written) 0#usize houtputLength as ⟨out,houtcome⟩
  have hbytes : counterBytes = core.num.U32.to_be_bytes counter := by
    apply Aeneas.Std.Array.ext
    simpa only [core.num.U32.to_be_bytes,Aeneas.Std.Array.from_val] using hcounterBytes
  simpa [hrestore,hwrite,hcounterSlice,hbytes,Aeneas.Std.Array.to_slice,Slice.from_val] using houtcome

/-- Supplied canonical digits and a counter produce the same addressed WOTS bytes as scalar signing. -/
@[step] theorem wots_chains_ethlib_spec (address : Address) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : EthLib.Cryptography.Sphincs.OtsKey)
    (digits : Aeneas.Std.Array U8 64#usize) (code : EthLib.Cryptography.Sphincs.Codeword)
    (counter : U32) (output : Slice U8) (oldTag : U32) (old2 old3 : Nat)
    (hdigits : ∀ i : Fin EthLib.Cryptography.Sphincs.Constants.V, (digits[i.val]!).val = (code[i]).val)
    (hhead : address.val.take 48 = typedKeyHead seed key oldTag old2 old3)
    (hout : 1028 ≤ output.val.length) :
    lean_sphincs.signing_tasks.wots_chains address secret (stepWord key.leaf) digits counter output ⦃ out =>
      FullSign.nativeBytes out.2.val =
        FullSign.wotsBytes seed secret key (UInt32.ofBitVec counter.bv,code) ++
          (FullSign.nativeBytes output.val).drop 1028 ∧
      TreePrimitives.frame out.1 seed key.layer key.tree ⦄ := by
  apply WP.spec_mono (wots_chains_spec address secret (stepWord key.leaf) digits counter output hout)
  intro out hcollect
  have hc := sign_collect_ethlib seed secret key digits code hdigits 64 0 address
    (output.val.setSlice! 0 (core.num.U32.to_be_bytes counter).val) oldTag old2 old3 hhead
    (by simpa only [List.length_setSlice!] using hout) (Nat.le_of_eq (by rfl))
  rw [←hcollect] at hc
  dsimp only at hc
  have hb := counter_header output.val counter hout
  have hcounter := counter_bytes_native counter
  constructor
  · simpa only [Nat.zero_mul,Nat.zero_add,Nat.add_zero,Nat.reduceMul,Nat.reduceAdd,
      hb.1,hb.2,←hcounter,complete_signature_bytes,FullSign.nativeBytes,FullSign.wotsBytes,Vector.toList] using hc.1
  · rcases hc.2 with ⟨tag,word2,word3,hframe⟩
    exact ⟨tag,stepWord key.leaf,stepWord word2,stepWord word3,hframe⟩

end RustCrypto.ParallelWots

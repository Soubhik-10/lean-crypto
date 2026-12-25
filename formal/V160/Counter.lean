module
public import LeanSphincs.Wots
import all LeanSphincs.Hash

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.digits Spec.wotsCounter
set_option maxHeartbeats 1600000

local notation "Node" => Block 20#usize
local notation "Address" => hash.HashContext

theorem be32 (x : U32) :
    native (core.num.U32.to_be_bytes x).val = Spec.be 4 x.val := by
  have bound : x.bv.toNat < 4294967296 := x.bv.isLt
  simp [native, core.num.U32.to_be_bytes, BitVec.toBEBytes, BitVec.toLEBytes, Spec.be, List.range_succ]
  repeat' constructor
  all_goals apply UInt8.toNat_inj.1
  all_goals simp only [UInt8.toNat_ofBitVec, UInt8.toNat_ofNat', BitVec.toNat_setWidth,
    BitVec.toNat_ushiftRight, Nat.shiftRight_eq_div_pow, UScalar.val]
  all_goals norm_num1
  all_goals simp only [U32.bv] at *
  all_goals omega

theorem encode (a : Address) (m : Node) (c : Block 4#usize) :
    hash.HashContext.encode a m c ⦃ out =>
      out.1.val = (RustCrypto.digest (a.val.take 42 ++ m.val ++ c.val)).val.take 20 ∧
      out.2.val.take 42 = a.val.take 42 ⦄ := by
  unfold hash.HashContext.encode
  simp only [hash.HashContext.encode.ENCODE_INPUT_BYTES, hash.NODE_INPUT_BYTES, hash.PREFIX_BYTES,
    params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.as_slice,
    alloy_primitives.utils.keccak256_uncached, Shared0T.Insts.CoreConvertAsRef.as_ref,
    Slice.Insts.CoreConvertAsRefSlice.as_ref]
  step*
  step with truncate_spec
  simp_all [List.slice, List.setSlice!, List.take_append, List.drop_append,
    List.append_assoc, List.take_of_length_le, List.drop_of_length_le]

theorem codeword_at (a : Address) (m : Node) (c : Block 4#usize) (fb : Node)
    (p : Bytes) (l t k : Nat)
    (ha : native (a.val.take 42) = p ++ Spec.adrs l t Spec.ENCODING k)
    (hf : fb.val = (RustCrypto.digest (a.val.take 42 ++ m.val ++ c.val)).val.take 20) :
    wots.codeword fb ⦃ o =>
      let ds := run (Spec.digits p l t k (native m.val) (native c.val))
      o.map (fun d => d.val.map UScalar.val) = if ds.sum = Spec.T then some ds else none ⦄ := by
  let xs := keccak (p ++ Spec.adrs l t Spec.ENCODING k ++ native m.val ++ native c.val)
  have hcode : native fb.val = xs.take 20 := by
    rw [hf, show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
      fun ys => by simp [native], keccak_input]
    have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
    rw [app, app, ha]
  apply WP.spec_mono (codeword fb xs (keccak_length _) hcode)
  intro o ho
  simp only [Spec.digits, run_bind, run_pure, run_map, run_hash]
  simp only [xs, base2b, keccak_length] at ho
  exact ho

/-- The source search preserves the address prefix and returns the same
    first counter and digits, or exhausts precisely the reference budget. -/
theorem find_encoding (address : Address) (m : Node) (limit : U64) (hlim : limit.val ≤ 2^32)
    (p : Bytes) (l t k : Nat)
    (ha : native (address.val.take 42) = p ++ Spec.adrs l t Spec.ENCODING k) :
    wots.find_encoding address m limit ⦃ out =>
      out.1.map (fun pair => (pair.1.val, pair.2.val.map UScalar.val)) =
        run (Spec.wotsCounter p l t k (native m.val) limit.val 0) ∧
      out.2.val.take 42 = address.val.take 42 ⦄ := by
  unfold wots.find_encoding wots.find_encoding_loop
  apply loop.spec_decr_nat (fun s : Address × U64 => limit.val-s.2.val)
    (fun s => s.1.val.take 42 = address.val.take 42 ∧
      run (Spec.wotsCounter p l t k (native m.val) limit.val 0) =
        run (Spec.wotsCounter p l t k (native m.val) (limit.val-s.2.val) s.2.val))
  · rintro ⟨a,c⟩ ⟨hp,hs⟩
    dsimp only at hp hs ⊢
    unfold wots.find_encoding_loop.body
    split
    · rename_i hrun
      have lt : c.val < limit.val := hrun
      have cast_eq : (UScalar.cast .U32 c).val = c.val := by
        rw [UScalar.cast_val_eq]
        exact Nat.mod_eq_of_lt (lt.trans_le hlim)
      have fuel : limit.val-c.val = (limit.val-(c.val+1))+1 := by omega
      rw [fuel, Spec.wotsCounter, run_bind] at hs
      simp only [lift, bind_ok]
      step with encode as ⟨fb,a',hf,ha'⟩
      step with codeword_at a m _ fb p l t k (by rw [hp,ha]) hf as ⟨o,test⟩
      rw [be32, cast_eq] at test
      split at test
      · rename_i hit
        rw [ite_eq_left hit, run_pure] at hs
        cases o with
        | none => cases test
        | some ds =>
          simp only [Option.map_some, Option.some.injEq] at test
          simp only [WP.spec_ok, Option.map_some, hs, cast_eq, test, ha', hp, and_self]
      · rename_i miss
        rw [ite_eq_right miss] at hs
        have hn := Option.map_eq_none_iff.mp test
        rw [hn]
        step as ⟨next,hnext⟩
        exact ⟨ha'.trans hp, by rwa [hnext], by omega⟩
    · rename_i stop
      have hz : limit.val-c.val = 0 := by have h : ¬c.val < limit.val := stop; omega
      rw [hz, Spec.wotsCounter, run_pure] at hs
      simp only [WP.spec_ok, Option.map_none, hs, hp, and_self]
  · simp

end V160.Source

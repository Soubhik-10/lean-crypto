module
public import LeanSphincs.Funs
public import V160.Verify
@[expose] public section

namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160
open leanSphincs HashSig

set_option maxHeartbeats 1500000

abbrev Block (n : Usize) := Aeneas.Std.Array U8 n

def native (xs : List U8) := xs.map fun b => UInt8.ofBitVec b.bv

theorem parameters :
    PUBLIC_KEY_BYTES.val = 2 * Spec.N ∧ MESSAGE_BYTES.val = Spec.MSG_LEN ∧
    SIGNATURE_BYTES.val = Spec.SIG ∧ SIGNATURE_LIMIT.val = Spec.Profile.standard.limit ∧
    params.KEPT_HEIGHT.val = Spec.Profile.standard.b ∧
    params.NODE_BYTES.val = valueBytes ∧ params.FORS_TREES.val = Sphincs.forsTreeCount ∧
    params.FORS_HEIGHT.val = Sphincs.forsTreeHeight ∧
    params.WOTS_CHAINS.val = Sphincs.chainCount ∧ params.CHAIN_END.val + 1 = Sphincs.chainLength ∧
    params.TARGET_SUM.val = Sphincs.targetSum ∧
    params.LAYER_HEIGHTS.val.map UScalar.val = Sphincs.layerHeights ∧
    native params.SEED_TAG.val = Spec.TAG ∧ native params.CONTEXT.val = Sphincs.contextString ∧
    signing.COUNTER_LIMIT = ok 4294967296#u64 := by
  with_unfolding_all repeat' constructor

theorem read_field (n : Usize) (s : Slice U8) :
    signature.Reader.take n s =
      if h : n.val ≤ s.val.length then
        ok (some (RustParser.readPrefix n s h), RustParser.readSuffix n s)
      else ok (none, s) := by
  split <;> rename_i h <;>
    simp [signature.Reader.take, core.slice.Slice.split_first_chunk, h,
      core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionNever.from_residual]

theorem wrong_length (key msg : Block 40#usize) (s : Slice U8)
    (h : s.val.length ≠ 6772) : verify key msg s = ok false := by
  have hsize : Slice.len s ≠ SIGNATURE_BYTES := by
    intro heq
    have := congrArg UScalar.val heq
    simp [SIGNATURE_BYTES] at this
    exact h this
  simp [verify, hsize]

attribute [local irreducible] Keccak.padBlock Keccak.rateBytes LeanVM.Semantics.keccakF1600
  Keccak.absorbBlockWith run

private theorem run_shake (input : Bytes) (h : input.length = 74) :
    run (Spec.shake256 input 52) =
      (Keccak.shake256With (m := Id) LeanVM.Semantics.keccakF1600 input 52).run.toList := by
  have hb (s : Model.KeccakState) (xs : Bytes) :
      run (Keccak.absorbBlockWith Model.queryPermutation s xs) =
        (Keccak.absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600 s xs).run := by
    with_unfolding_all rfl
  rw [Spec.shake256, run_map, Keccak.shake256With, Keccak.shake256With, h]
  simp only [show 74 / Keccak.rate = 0 from rfl, show (52-1) / Keccak.rate = 0 from rfl,
    Keccak.absorbWith, Keccak.squeezeWith, run_bind, run_pure, hb]
  rfl

private theorem first_twenty (π : Model.KeccakState → Id Model.KeccakState) (input : Bytes) :
    (Keccak.shake256With π input 20).run.toList =
      (Keccak.shake256With π input 52).run.toList.take 20 := by
  apply List.ext_getElem
  · simp
  · intro i h₁ h₂
    rw [List.getElem_take]
    simp only [Keccak.shake256With, Id.run, Bind.bind, Pure.pure, Vector.getElem_toList,
      Vector.getElem_ofFn]
    rfl

private theorem expand_reads (input : Bytes) (h : input.length = 74) :
    let r := Implementation.Shake256.finalize input
    let (p, r) := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 r 20
    let (prf, _) := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 r 32
    let o := run (Spec.shake256 input 52)
    p = o.take 20 ∧ prf = o.drop 20 := by
  dsimp only [Implementation.Shake256.finalize, Implementation.Shake256.read]
  rw [run_shake input h, List.drop_zero]
  exact ⟨first_twenty _ _, rfl⟩

set_option maxRecDepth 8192
@[local step] theorem context_new_spec (public_key : Block 40#usize) :
    hash.HashContext.new public_key ⦃ out =>
      out.val = public_key.val.take 20 ++ List.replicate 62 0#u8 ⦄ := by
  unfold hash.HashContext.new
  simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray,
    params.NODE_BYTES]
  step*
  simp_all [List.slice, List.setSlice!]

@[local step] theorem set_domain_spec (self : hash.HashContext) (domain pair : U32) :
    hash.HashContext.set_domain self domain pair ⦃ out =>
      out.val = ((self.val.set 29 (UScalar.cast .U8 domain)).setSlice!
        30 (core.num.U32.to_be_bytes pair).val).setSlice! 34 (List.replicate 8 0#u8) ⦄ := by
  unfold hash.HashContext.set_domain
  simp only [hash.PREFIX_BYTES, params.NODE_BYTES]
  step*
  simp_all [core.num.U32.to_be_bytes]

@[local step] private theorem hash_context_secrets_spec (self : hash.HashContext)
    (seed : Block 32#usize) :
    hash.HashContext.secrets self seed ⦃ out =>
      out = Implementation.Shake256.finalize
        ((self.val.take 42 ++ seed.val).map fun b => UInt8.ofBitVec b.bv) ⦄ := by
  unfold hash.HashContext.secrets
  delta sha3.Shake256.Insts.CoreDefaultDefault.default sha3.Shake256.Insts.Digest_1Update.update
    sha3.Shake256.Insts.Digest_1ExtendableOutputShake256Reader.finalize_xof
  simp only [hash.PREFIX_BYTES,
    params.NODE_BYTES, sha3.Shake256.Insts.DigestUpdate.update,
    alloy_primitives.bits.fixed.FixedBytes.as_slice,
    sha3.Shake256.Insts.DigestExtendableOutputShake256Reader.finalize_xof]
  step*
  simp_all [List.slice, Implementation.Shake256.update, Aeneas.Std.Array.to_slice]

@[local step] private theorem secret_reader_take_spec (reader : hash.SecretReader) (n : Usize) :
    hash.SecretReader.take n reader ⦃ bytes next =>
      let output := Implementation.Shake256.read LeanVM.Semantics.keccakF1600 reader n.val
      bytes.val = output.1.map (fun b => (⟨b.toBitVec⟩ : U8)) ∧ next = output.2 ⦄ := by
  unfold hash.SecretReader.take
  delta Aeneas.Std.Array.to_slice_mut sha3.Shake256Reader.Insts.Digest_1XofReader.read
  simp [lift, Aeneas.Std.Array.to_slice, Aeneas.Std.Array.from_slice,
    sha3.Shake256Reader.Insts.DigestXofReader.read, Implementation.Shake256.read_length,
    WP.spec_ok]

private theorem write_byte {n : Usize} (a : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexUsizeSlice U8)) a i
      ⦃ _ back => ∀ b, (back b).val = a.val.set i.val b ⦄ := by
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexUsizeSlice]
  step*
  simp_all [Aeneas.Std.Array.from_slice, Aeneas.Std.Array.to_slice]

private def seedDomain : Bytes :=
  Spec.TAG ++ List.replicate 8 0 ++ Spec.be 1 Spec.Profile.standard.b ++ Spec.adrs 0 0 Spec.KEYS

private theorem expand_bytes (seed : Block 32#usize) :
    signing.expand_key seed ⦃ pk prf =>
      let o := run (Spec.shake256 (seedDomain ++ native seed.val) 52)
      native pk.val = o.take 20 ∧ native prf.val = o.drop 20 ⦄ := by
  unfold native
  unfold signing.expand_key
  simp only [alloy_primitives.bits.fixed.FixedBytes.ZERO, params.SEED_TAG,
    params.NODE_BYTES, params.KEPT_HEIGHT,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
    lean_sphincs.core.ops.index.IndexMutArray, Aeneas.Std.core.ops.index.IndexMutArray,
    alloy_primitives.bits.fixed.FixedBytes.new]
  step*
  step with write_byte (index_mut_back s3) i1 (by scalar_tac) as ⟨_, back, hback⟩
  step*
  have hprefix : (address1.val.take 42).map (fun b => UInt8.ofBitVec b.bv) =
      seedDomain := by
    rw [address1_post, address_post, hback, s1_post2, s3_post, s2_post, i1_post, i2_post]
    simp [List.setSlice!, Aeneas.Std.Array.to_slice, core.num.U32.to_be_bytes]
    decide +kernel
  have hs : secrets = Implementation.Shake256.finalize
      (seedDomain ++ native seed.val) := by
    rw [secrets_post, List.map_append, hprefix]
    rfl
  rw [a_post, a1_post, secrets1_post, hs]
  have len : (seedDomain ++ native seed.val).length = 74 := by
    rw [List.length_append, show seedDomain.length = 42 by decide +kernel]
    simp [native]
  simpa only [List.map_map, Function.comp_def, UInt8.ofBitVec_toBitVec,
    List.map_id_fun', id_eq, native] using expand_reads (seedDomain ++ native seed.val) len

/-- The two translated XOF reads give the standard-profile public seed and PRF. -/
theorem expand_key (seed : Block 32#usize) :
    signing.expand_key seed ⦃ pk prf =>
      let sk := (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2
      native pk.val = sk.P ∧ native prf.val = sk.prf ⦄ := by
  apply WP.spec_mono (expand_bytes seed)
  rintro ⟨p, k⟩ h
  simp only [Spec.keygen, ite_eq_left (by decide : Spec.Profile.standard.b < 20), run_bind, run_pure]
  exact h

/-- This equality includes every signature byte, both error constructors and the layer number. -/
theorem cached_eq_one_shot (seed : Block 32#usize) (msg : Block 40#usize) :
    (do let key ← signing.SigningKey.from_seed seed
        key.sign msg) = signing.sign seed msg := by
  have limit : signing.COUNTER_LIMIT = ok 4294967296#u64 := by
    unfold signing.COUNTER_LIMIT
    rfl
  unfold signing.SigningKey.from_seed signing.sign
  simp only [signing.sign_with_limit, limit, bind_ok]
  have total : ∃ p, signing.expand_key seed = ok p := by
    have ht := expand_key seed
    cases h : signing.expand_key seed with
    | ret x => exact ⟨x, rfl⟩
    | div => simp [h] at ht
    | vis e k => simp [h] at ht
  obtain ⟨⟨pk, prf⟩, h⟩ := total
  simp only [h, alloy_primitives.bits.fixed.FixedBytes.ZERO, Array.Insts.ZeroizeZeroize.zeroize, bind_ok]
  let build := signing.build_top seed pk (Aeneas.Std.Array.repeat 40#usize 0#u8)
  have assoc := Aeneas.Std.bind_assoc build
    (fun (top, key) => ok (⟨seed, key, top⟩ : signing.SigningKey))
    (fun key => key.sign msg)
  refine assoc.trans ?_
  refine congrArg (Aeneas.Std.bind build) ?_
  funext ⟨top, key⟩
  simp [signing.SigningKey.sign, h, limit, Array.Insts.ZeroizeZeroize.zeroize]

private theorem byte_ne (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ ¬(x = y) ⦄ := by
  simp [WP.spec_ok]

private theorem compare_root (key : Block 40#usize) (root : Block 20#usize) :
    verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes20Bool.call_once key root ⦃ out =>
      out = decide (root.val = key.val.drop 20) ⦄ := by
  unfold verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes20Bool.call_once
  simp only [alloy_primitives.bits.fixed.FixedBytes.as_slice, params.NODE_BYTES,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray]
  step as ⟨tail, ht, _⟩
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 root.to_slice tail byte_ne)
  intro result hresult
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, Slice.eq_iff, Aeneas.Std.Array.to_slice, Slice.from_val, ht] using hresult

/-- Separate the two checks performed by the public entry point from internal recovery. -/
theorem verify_api (key msg : Block 40#usize) (s : Slice U8) :
    verify key msg s =
      if s.val.length = 6772 then do
        let root ← verifier.recover_root key msg s
        ok (root.any fun v => decide (v.val = key.val.drop 20))
      else ok false := by
  split
  · rename_i h
    have hs : Slice.len s = SIGNATURE_BYTES := by
      apply UScalar.eq_of_val_eq
      simpa [SIGNATURE_BYTES] using h
    rw [verify, ite_eq_left hs]
    apply congrArg (Aeneas.Std.bind (verifier.recover_root key msg s))
    funext root
    cases root with
    | none => rfl
    | some r =>
      have hc := compare_root key r
      unfold core.option.Option.is_some_and
      change verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes20Bool.call_once key r = _
      generalize verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes20Bool.call_once key r = result at hc ⊢
      cases result with
      | ret v => simp only [WP.spec_ok] at hc; rw [hc]; rfl
      | div => simp at hc
      | vis e k => simp at hc
  · exact wrong_length _ _ _ ‹_›

end V160.Source

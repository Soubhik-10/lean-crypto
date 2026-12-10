module
public import RustCrypto.Verification.Core
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WholeVerifier

private theorem byte_ne_spec (x y : U8) : core.cmp.PartialEqU8.ne x y ⦃ b => b ↔ ¬(x = y) ⦄ := by
  simp [WP.spec_ok]

/-- The final Rust byte comparison checks all 18 root bytes after the public seed. -/
@[step] theorem compare_root_spec (key : Aeneas.Std.Array U8 36#usize) (root : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes18Bool.call_once key root ⦃ out =>
      out = decide (root.val = key.val.drop 18) ⦄ := by
  unfold lean_sphincs.verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes18Bool.call_once
  simp only [alloy_primitives.bits.fixed.FixedBytes.as_slice, lean_sphincs.params.NODE_BYTES,
    alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray,Aeneas.Std.core.ops.index.IndexArray]
  step as ⟨tail,htail,hlen⟩
  apply WP.spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU8 root.to_slice tail byte_ne_spec)
  intro result hresult
  apply Bool.eq_iff_iff.mpr
  simpa only [decide_eq_true_eq, Slice.eq_iff, Aeneas.Std.Array.to_slice, Slice.from_val, htail] using hresult

@[step] theorem option_compare_spec (key : Aeneas.Std.Array U8 36#usize) (root : Option (Aeneas.Std.Array U8 18#usize)) :
    core.option.Option.is_some_and lean_sphincs.verify.closure.Insts.CoreOpsFunctionFnOnceTupleFixedBytes18Bool root key
      ⦃ out => out = (root.map (fun value => decide (value.val = key.val.drop 18))).getD false ⦄ := by
  cases root with
  | none => simp only [core.option.Option.is_some_and,Option.map_none,Option.getD_none,WP.spec_ok]
  | some node =>
    unfold core.option.Option.is_some_and
    apply WP.spec_mono (compare_root_spec key node)
    intro result hresult
    simpa only [Option.map_some,Option.getD_some] using hresult

end RustCrypto.WholeVerifier

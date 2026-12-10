module
public import RustCrypto.Wots.Chain
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.BuildRoot
open RustCrypto.WotsChain
open lean_sphincs.tree (TreeKind)

def finish (address : Address) (kind : TreeKind) (path : Slice Node)
    (height index target : U32) (node selected : Node) :
    Result ((Node × Node) × Address × TreeKind × Slice Node) := do
  let shifted ← target >>> height
  let sibling ← lift (shifted ^^^ 1#u32)
  if index = sibling then
    let level ← lift (UScalar.cast .Usize height)
    let (entry, back) ← core.slice.Slice.get_mut (core.slice.index.SliceIndexUsizeSlice Node) path level
    match entry with
    | none => ok ((node, selected), address, kind, back none)
    | some _ => ok ((node, selected), address, kind, back (some node))
  else ok ((node, selected), address, kind, path)

theorem finish_spec (address : Address) (kind : TreeKind) (path : Slice Node)
    (height index target : U32) (node selected : Node) (hh : height.val < 32) :
    finish address kind path height index target node selected ⦃ out => out.1 = (node, selected) ∧ out.2.1 = address ∧ out.2.2.1 = kind ⦄ := by
  unfold finish
  step as ⟨shifted, hshift⟩
  step as ⟨sibling, hsibling⟩
  by_cases hmatch : index = sibling
  · rw [ite_eq_left hmatch]
    step as ⟨level, hlevel⟩
    simp only [Aeneas.Std.uncurry, core.slice.Slice.get_mut, core.slice.index.Usize.get_mut, Aeneas.Std.bind_ok]
    cases path[level]? <;> simp [WP.spec_ok]
  · simp [hmatch, WP.spec_ok]

end RustCrypto.BuildRoot

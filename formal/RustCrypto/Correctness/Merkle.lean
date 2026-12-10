module
public import RustCrypto.Tree.Build.RootBridge
@[expose] public section
namespace RustCrypto.CanonicalCorrectness
open Sphincs RustCrypto.BuildRoot

/-- Folding a leaf with its siblings reaches its ancestor, with the child order determined by the leaf index. -/
theorem climb_path (leaves : Nat → Digest) (parent : Nat → Nat → HashSig.HashInput → Digest)
    (index : Nat) (path : Nat → Digest) (height : Nat)
    (hp : ∀ z < height, path z = merkleNode leaves parent z (siblingIndex index z)) :
    foldPath (m := Id) (fun z => parent (z+1)) index path height (leaves index) =
      merkleNode leaves parent height (index/2^height) := by
  induction height with
  | zero => simp [foldPath, merkleNode, Pure.pure]
  | succ z ih =>
    let i := index/2^z
    have hpar : index/2^(z+1) = i/2 := by rw [Nat.pow_succ, ← Nat.div_div_eq_div_mul]
    have hd : (i ^^^ 1) / 2 = i / 2 := by simp [Nat.xor_div_two]
    have hm : (i ^^^ 1) % 2 = 1 ↔ i % 2 ≠ 1 := by simp; omega
    simp only [foldPath, Bind.bind, ih (fun n hn => hp n (by omega)), hp z (by omega),
      merkleNode, hpar, siblingIndex, Nat.testBit_eq_decide_div_mod_eq]
    by_cases hr : i%2 = 1
    · have hi : i = 2*(i/2)+1 := by omega
      have hs : i ^^^ 1 = 2*(i/2) := by omega
      simp only [show index/2^z = i from rfl,hr,decide_true,ite_true,hs]
      rw [← hi]
    · have hi : i = 2*(i/2) := by omega
      have hs : i ^^^ 1 = 2*(i/2)+1 := by omega
      simp only [show index/2^z = i from rfl,hr,decide_false,Bool.false_eq_true,ite_false,hs]
      rw [← hi]
end RustCrypto.CanonicalCorrectness

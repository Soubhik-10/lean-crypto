module
public import RustCrypto.Wots.Avx2.Scatter
public import RustCrypto.Hash.TweakableBridge
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsAvx2
open RustCrypto.BatchNodes (width)
open RustCrypto.WotsChain RustCrypto.TweakableBridge
set_option maxHeartbeats 300000
set_option maxRecDepth 8192

theorem native_set_read (nodes : Aeneas.Std.Array Node 36#usize) (index : Usize) (value : Node)
    (j : Nat) (hj : j < 36) : nativeNode ((nodes.set index value)[j]!) =
      if j = index.val then nativeNode value else nativeNode (nodes[j]!) := by
  rw [RustCrypto.BatchNodes.array_set_read nodes index value j hj]
  split <;> rfl

def selected (chains : Aeneas.Std.Array Usize width) (start fuel j : Nat) : Bool :=
  (List.range' start fuel).any fun lane => j == (chains[lane]!).val

/-- Simultaneous group hashes are written back to the selected absolute chain indices. -/
theorem scatter_native (chains : Aeneas.Std.Array Usize width) (values : Aeneas.Std.Array Node width)
    (f : Nat → Sphincs.Bytes) (hvalues : ∀ lane < width.val, nativeNode (values[lane]!) = f (chains[lane]!).val)
    (j : Nat) (hj : j < 36) (fuel start : Nat) (nodes : Aeneas.Std.Array Node 36#usize)
    (hroom : start+fuel ≤ width.val) :
    nativeNode ((scatter chains values fuel start nodes)[j]!) =
      if selected chains start fuel j then f j else nativeNode (nodes[j]!) := by
  induction fuel generalizing start nodes with
  | zero => simp [scatter,selected]
  | succ n ih =>
    rw [scatter,ih (start+1) _ (by omega),native_set_read _ _ _ _ hj]
    simp only [selected,List.range'_succ,List.any_cons,Bool.or_eq_true,beq_iff_eq]
    have hv := hvalues start (by omega)
    by_cases tail : ((List.range' (start+1) n).any (fun l => j == (chains[l]!).val)) = true <;>
      by_cases h : j = (chains[start]!).val <;> simp only [tail,h,hv,ite_true,ite_false,
        true_or,false_or,or_true] <;> simp_all

end RustCrypto.WotsAvx2

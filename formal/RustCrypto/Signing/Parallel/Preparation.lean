module
public import RustCrypto.Signing.Parallel.Workers
public import RustCrypto.Signing.Cached.FromTop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelPreparation
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

/-- Source calls and explicit indexed routing for the parallel prepared-key adapter. -/
structure Trace (secret : Aeneas.Std.Array U8 32#usize) where
  seed : Node
  skPrf : Aeneas.Std.Array U8 32#usize
  expandCall : lean_sphincs.signing.expand_key secret = .ok (seed,skPrf)
  publicKey : Aeneas.Std.Array U8 32#usize
  seedRouting : publicKey.val.take 16 = seed.val
  task : Fin 1024 → Node
  initial : Fin 1024 → Node
  actual : Fin 1024 → Node
  completed : List (Fin 1024)
  complete : ∀ i, i ∈ completed
  dispatched : actual = ParallelSchedule.runIndexed task initial completed
  calls : ∀ i : Fin 1024,
    lean_sphincs.signing_tasks.top_leaf publicKey secret (stepWord i.val) = .ok (task i)
  leaves : ParallelTree.Leaves
  leafRouting : ∀ i : Fin 1024, leaves[i.val]! = actual i
  top : lean_sphincs.tree.TopTree
  topCall : lean_sphincs.signing_tasks.top_from_leaves publicKey leaves = .ok top
  key : lean_sphincs.cached.SigningKey
  keyCall : lean_sphincs.cached.SigningKey.from_top secret top = .ok key

/-- Canonical source workers and indexed assembly establish the cached signing invariant. -/
theorem prepare_cache (secret : Aeneas.Std.Array U8 32#usize) (trace : Trace secret) :
    Cached.valid trace.key secret := by
  have material := KeyMaterial.expand_key_ethlib_spec secret
  rw [trace.expandCall] at material
  simp only [WP.spec_ok] at material
  have scheduled : trace.actual = trace.task := by
    rw [trace.dispatched]
    exact ParallelSchedule.runIndexed_eq_of_coverage trace.task trace.initial trace.completed trace.complete
  have leaves : ∀ j < 1024,
      nativeNode (trace.leaves[j]!) = TopCache.value trace.seed secret 0 j := by
    intro j hj
    have jvalue : (stepWord j).val = j := by
      change j % 4294967296 = j
      exact Nat.mod_eq_of_lt (by omega)
    have source := ParallelWorkers.top_leaf_ethlib_spec trace.publicKey trace.seed secret
      (stepWord j) trace.seedRouting
    rw [trace.calls ⟨j,hj⟩] at source
    simp only [WP.spec_ok,jvalue] at source
    rw [trace.leafRouting ⟨j,hj⟩,scheduled]
    exact source
  have top := ParallelTree.top_from_leaves_ethlib_spec trace.publicKey trace.seed secret trace.leaves
    trace.seedRouting leaves
  rw [trace.topCall] at top
  simp only [WP.spec_ok] at top
  have key := Cached.from_top_ethlib_spec secret trace.top trace.seed material.1 top
  rw [trace.keyCall] at key
  simpa only [WP.spec_ok] using key

end RustCrypto.ParallelPreparation

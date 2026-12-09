module
public import RustCrypto.Signing.Parallel.Composition.Model
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelComposition
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open EthLib.Cryptography.Sphincs (Layer OtsKey)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- The unextracted adapter interface fixes concrete dispatch, routing and ordered collection.
Its premises are primitive source calls and executor behavior, not signature correctness. -/
structure AdapterTrace (key : lean_sphincs.cached.SigningKey) (message : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (workers : Nat) (plan : lean_sphincs.signing_tasks.SigningPlan) where
  planCall : lean_sphincs.signing_tasks.plan key.seed message key.public_key = .ok plan
  bottom : LowerTrace key.public_key key.seed (OtsKey.ofIndex .bottom (index plan.digest))
    (lower_leaf_bound plan.digest .bottom rfl)
  middle : LowerTrace key.public_key key.seed (OtsKey.ofIndex .middle (index plan.digest))
    (lower_leaf_bound plan.digest .middle rfl)
  forest : ForestTrace key.public_key key.seed plan.digest
  topPath : ParallelXmss.Path
  topPathCall : lean_sphincs.tree.TopTree.path key.top
    (stepWord (OtsKey.ofIndex .top (index plan.digest)).leaf) = .ok topPath
  pieces : ParallelFinish.Pieces
  wots : ∀ layer : Layer,
    WotsTrace key.public_key key.seed (OtsKey.ofIndex layer (index plan.digest))
      (match layer with | .bottom => forest.finished.1 | .middle => bottom.finished.1 | .top => middle.finished.1)
      limit workers (pieces.val[layer.toNat]!)
  paths : ParallelFinish.Paths
  pathRouting : ∀ layer : Layer, paths.val[layer.toNat]! =
    (match layer with | .bottom => bottom.finished.2 | .middle => middle.finished.2 | .top => topPath)
  result : core.result.Result (Aeneas.Std.Array U8 7740#usize) lean_sphincs.signing.SignError
  finishCall : lean_sphincs.signing_tasks.finish_signature plan.rho forest.finished.2 pieces paths = .ok result

theorem adapter_trace_refinement (key : lean_sphincs.cached.SigningKey) (message : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (workers : Nat) (hvalid : Cached.valid key key.seed)
    (plan : lean_sphincs.signing_tasks.SigningPlan) (trace : AdapterTrace key message limit workers plan) :
    FullSign.nativeResult trace.result = FullSign.Native.signWithLimit (nativeSeed key.seed) (nativeSeed message) limit.val := by
  obtain ⟨_,seed,root,hseed,hkey,hroot,hcache⟩ := hvalid
  have hprefix : key.public_key.val.take 16 = seed.val := by
    rw [hkey]
    have hs : seed.val.length = 16 := by simp
    rw [List.take_append,List.take_of_length_le (by omega)]
    simp only [hs,Nat.sub_self,List.take_zero,List.append_nil]
  have planned := ParallelPlan.plan_ethlib_spec key.seed message key.public_key seed root hseed hkey
  rw [trace.planCall] at planned
  simp only [WP.spec_ok] at planned
  have bottom := lower_trace_spec key.public_key seed key.seed (OtsKey.ofIndex .bottom (index plan.digest))
    (lower_leaf_bound plan.digest .bottom rfl) rfl hprefix trace.bottom
  have middle := lower_trace_spec key.public_key seed key.seed (OtsKey.ofIndex .middle (index plan.digest))
    (lower_leaf_bound plan.digest .middle rfl) rfl hprefix trace.middle
  have forest := forest_trace_spec key.public_key seed key.seed plan.digest hprefix trace.forest
  have top := cache_path_bytes key.top seed key.seed plan.digest trace.topPath hcache trace.topPathCall
  have messages : ∀ layer : Layer,
      nativeNode (routedMessage trace.forest.finished trace.bottom.finished trace.middle.finished layer) =
        stageMessage seed key.seed plan.digest layer := by
    intro layer
    cases layer with
    | bottom => exact forest.1
    | middle => exact bottom.1
    | top => exact middle.1
  have pieces : PiecesCorrect trace.pieces seed key.seed plan.digest limit.val := by
    intro layer
    have proof := wots_trace_spec key.public_key seed key.seed (OtsKey.ofIndex layer (index plan.digest))
      (routedMessage trace.forest.finished trace.bottom.finished trace.middle.finished layer) limit workers
      (trace.pieces.val[layer.toNat]!) hprefix (trace.wots layer)
    simpa only [messages layer,choice] using proof
  have paths : PathsCorrect trace.paths seed key.seed plan.digest := by
    intro layer
    rw [trace.pathRouting layer]
    cases layer with
    | bottom => exact bottom.2
    | middle => exact middle.2
    | top => exact top
  have assembled := ParallelFinish.finish_signature_spec plan.rho trace.forest.finished.2 trace.pieces trace.paths
  rw [trace.finishCall] at assembled
  simp only [WP.spec_ok] at assembled
  have signed : FullSign.nativeResult trace.result =
      FullSign.signFromDigest seed key.seed plan.digest plan.rho limit.val := by
    rw [native_finish_result,assembled]
    exact assembly_sign_from_digest plan.rho trace.forest.finished.2 trace.pieces trace.paths seed key.seed
      plan.digest limit.val forest.2 pieces paths
  apply FullSign.public_refinement_native key.seed message limit trace.result
  unfold FullSign.publicRefinement
  exact ⟨seed,plan.rho,plan.digest,hseed,by simpa only [hseed] using planned.1,
    by simpa only [hroot] using planned.2.1,signed⟩

theorem adapter_trace_sign (key : lean_sphincs.cached.SigningKey) (secret message : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (workers : Nat) (hvalid : Cached.valid key secret)
    (plan : lean_sphincs.signing_tasks.SigningPlan) (trace : AdapterTrace key message limit workers plan) :
    FullSign.nativeResult trace.result = FullSign.Native.signWithLimit (nativeSeed secret) (nativeSeed message) limit.val := by
  have self : Cached.valid key key.seed := by rw [hvalid.1]; exact hvalid
  simpa only [hvalid.1] using adapter_trace_refinement key message limit workers self plan trace

/-- The actual plan's raw machine-word slots normalize to the addresses used by the adapter interface. -/
theorem adapter_plan_routing (key : lean_sphincs.cached.SigningKey) (secret message : Aeneas.Std.Array U8 32#usize)
    (limit : U64) (workers : Nat) (hvalid : Cached.valid key secret)
    (plan : lean_sphincs.signing_tasks.SigningPlan) (trace : AdapterTrace key message limit workers plan) :
    ∀ layer : Layer, plan.layers[layer.toNat]! = ParallelPlan.keyPair (index plan.digest) layer := by
  obtain ⟨hsecret,seed,root,hseed,hkey,_,_⟩ := hvalid
  have planned := ParallelPlan.plan_ethlib_spec secret message key.public_key seed root hseed hkey
  have called := trace.planCall
  rw [hsecret] at called
  rw [called] at planned
  simp only [WP.spec_ok] at planned
  exact planned.2.2

/-- Parallel preparation and signing compose through the same immutable cache invariant. -/
theorem prepared_adapter_trace_sign (secret message : Aeneas.Std.Array U8 32#usize) (limit : U64) (workers : Nat)
    (preparation : ParallelPreparation.Trace secret)
    (plan : lean_sphincs.signing_tasks.SigningPlan) (trace : AdapterTrace preparation.key message limit workers plan) :
    FullSign.nativeResult trace.result = FullSign.Native.signWithLimit (nativeSeed secret) (nativeSeed message) limit.val := by
  exact adapter_trace_sign preparation.key secret message limit workers
    (ParallelPreparation.prepare_cache secret preparation) plan trace

end RustCrypto.ParallelComposition

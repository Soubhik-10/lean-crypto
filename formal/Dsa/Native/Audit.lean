import LeanCrypto.Audit

open Lean

private def audit (variants : List String) : CoreM Unit := do
  let mut required := variants.flatMap fun v =>
    [Name.str (Name.str `Dsa.Native v) "parameters",
     Name.str (Name.str `Dsa.Native v) "core"]
  required := required ++ [
    `Dsa.Native.Traits.store_eq, `Dsa.Native.Traits.digest,
    `Dsa.Native.Traits.ml44, `Dsa.Native.Traits.ml65,
    `Dsa.Native.Traits.slh128s, `Dsa.Native.Traits.slh256s, `Dsa.Native.Traits.slh256f]
  required := `LeanCrypto.Shake.dispatch :: `LeanCrypto.Shake.short_update :: required
  for v in variants.filter (·.startsWith "Ml") do
    required := Name.str (Name.str `Dsa.Native v) "embedded" :: required
    required := Name.str (Name.str `Dsa.Native v) "prepared" :: required
    required := Name.str (Name.str `Dsa.Native v) "native_verdict" :: required
    required := Name.str (Name.str `Dsa.Native v) "public_roundtrip" :: required
  if variants.any (·.startsWith "Ml") then
    required := required ++ [
      `Dsa.Native.MlTransform.estimate, `Dsa.Native.MlTransform.signed_bounds,
      `Dsa.Native.MlTransform.table_eq, `Dsa.Native.MlTransform.indices,
      `Dsa.Native.MlTransform.ntt_layer, `Dsa.Native.MlTransform.intt_layer,
      `Dsa.Native.MlTransform.inverse_length, `Dsa.Native.MlTransform.final_scale,
      `Dsa.Native.MlTransform.ntt_eq, `Dsa.Native.MlTransform.intt_eq,
      `Dsa.Native.MlTransform.add_pointwise, `Dsa.Native.MlTransform.row_product,
      `Dsa.Native.MlTransform.from_seed, `Dsa.Native.MlTransform.generated_rows,
      `Dsa.Native.MlTransform.scaled_range, `Dsa.Native.MlTransform.prepared,
      `Dsa.Native.MlComposition.roots, `Dsa.Native.MlComposition.undo_layer,
      `Dsa.Native.MlComposition.inverse, `Dsa.Native.MlComposition.right_inverse,
      `Dsa.Native.MlComposition.linear, `Dsa.Native.MlComposition.transformed_shift,
      `Dsa.Native.MlComposition.product_terms, `Dsa.Native.MlComposition.convolution,
      `Dsa.Native.MlComposition.transform, `Dsa.Native.MlComposition.linearity,
      `Dsa.Native.MlComposition.same_key, `Dsa.Native.MlComposition.prepared_row_eq,
      `Dsa.Native.MlComposition.row_dot, `Dsa.Native.MlComposition.expansion,
      `Dsa.Native.MlComposition.public_term, `Dsa.Native.MlComposition.sparse_product,
      `Dsa.Native.MlComposition.payload, `Dsa.Native.MlComposition.decoded,
      `Dsa.Native.MlComposition.admissible_output, `Dsa.Native.MlComposition.hint_output,
      `Dsa.Native.MlComposition.center_roundtrip, `Dsa.Native.MlComposition.center_small,
      `Dsa.Native.MlComposition.primitive_calls,
      `Dsa.Native.MlComposition.cached_matrix, `Dsa.Native.MlComposition.cached_row,
      `Dsa.Native.MlComposition.commitment, `Dsa.Native.MlComposition.challenge_bytes,
      `Dsa.Native.MlComposition.trial_eq, `Dsa.Native.MlComposition.signed,
      `Dsa.Native.MlComposition.successful, `Dsa.Native.MlComposition.encoded_success,
      `Dsa.Native.MlComposition.accepted, `Dsa.Native.MlComposition.public_roundtrip,
      `Dsa.Native.MlLink.error_preserves_output,
      `Dsa.Native.MlLink.canonical_reduces, `Dsa.Native.MlLink.center_correct,
      `Dsa.Native.MlLink.add_correct, `Dsa.Native.MlLink.mul_correct, `Dsa.Native.MlLink.divide44, `Dsa.Native.MlLink.divide65,
      `Dsa.Ml.Arithmetic.reduceFold_correct,
      `Dsa.Native.MlEmbedded.prefix_value, `Dsa.Native.MlEmbedded.short_value,
      `Dsa.Native.MlEmbedded.assemble_value, `Dsa.Native.MlEmbedded.polynomial_product,
      `Dsa.Native.MlEmbedded.twiddle, `Dsa.Native.MlEmbedded.division,
      `Dsa.Native.MlEmbedded.decompose,
      `Dsa.Native.MlWire.word_append, `Dsa.Native.MlWire.word_read,
      `Dsa.Native.MlWire.buffer_budget, `Dsa.Native.MlWire.pack_loop,
      `Dsa.Native.MlWire.pack_aligned, `Dsa.Native.MlWire.unpack_loop,
      `Dsa.Native.MlWire.polynomial_roundtrip, `Dsa.Native.MlWire.norm_check,
      `Dsa.Native.MlWire.response_decode,
      `Dsa.Native.MlSampling.refills, `Dsa.Native.MlSampling.uniform, `Dsa.Native.MlSampling.nonce,
      `Dsa.Native.MlSampling.eta_stream, `Dsa.Native.MlSampling.mask_stream,
      `Dsa.Native.MlSampling.challenge_stream, `Dsa.Native.MlSampling.challenge_bytes,
      `Dsa.Native.MlSampling.address, `Dsa.Native.MlSampling.matrix,
      `Dsa.Native.MlSampling.sampler_bounds, `Dsa.Native.MlSampling.sampled_roundtrip,
      `Dsa.Native.MlSampling.sampling44, `Dsa.Native.MlSampling.sampling65,
      `Dsa.Native.MlMatrix.transfer_eq, `Dsa.Native.MlMatrix.pack_eq,
      `Dsa.Native.MlMatrix.refill_eq, `Dsa.Native.MlMatrix.matrix_eq, `Dsa.Native.MlMatrix.selected_eq,
      `Dsa.Native.MlStreams.little_endian, `Dsa.Native.MlStreams.matrix_input,
      `Dsa.Native.MlStreams.matrix_read, `Dsa.Native.MlStreams.eta_read,
      `Dsa.Native.MlStreams.mask_read, `Dsa.Native.MlStreams.next_position,
      `Dsa.Native.MlStreams.challenge_read, `Dsa.Native.MlStreams.streams,
      `Dsa.Native.MlStreams.matrix_suffix, `Dsa.Native.MlStreams.eta_suffix,
      `Dsa.Native.MlStreams.challenge_suffix,
      `Dsa.Native.MlStreams.composed44, `Dsa.Native.MlStreams.composed65,
      `Dsa.Native.MlHints.increasing_iff, `Dsa.Native.MlHints.parse_iff,
      `Dsa.Native.MlHints.canonical_payload,
      `Dsa.Native.MlVerdict.decompose, `Dsa.Native.MlVerdict.correction, `Dsa.Native.MlVerdict.hint,
      `Dsa.Native.MlVerdict.packed, `Dsa.Native.MlVerdict.product_eq, `Dsa.Native.MlVerdict.row_product,
      `Dsa.Native.MlVerdict.reconstruction, `Dsa.Native.MlVerdict.compared, `Dsa.Native.MlVerdict.contract,
      `Dsa.Native.MlVerdict.verdict, `Dsa.Native.MlVerdict.verdict44, `Dsa.Native.MlVerdict.verdict65,
      `Dsa.Native.MlVerdict.stable, `Dsa.Native.MlVerdict.corrected_high, `Dsa.Native.MlVerdict.linearity,
      `Dsa.Native.MlVerdict.recovery, `Dsa.Native.MlVerdict.roundtrip]
  if variants.any (·.startsWith "Slh") then
    for v in variants.filter (·.startsWith "Slh") do
      required := Name.str (Name.str `Dsa.Native v) "construction" :: required
      required := Name.str (Name.str `Dsa.Native v) "verifier" :: required
      required := Name.str (Name.str `Dsa.Native v) "live_verifier" :: required
      required := Name.str (Name.str `Dsa.Native v) "source" :: required
      required := Name.str (Name.str `Dsa.Native v) "prepared" :: required
      required := Name.str (Name.str `Dsa.Native v) "buffers" :: required
      required := Name.str (Name.str `Dsa.Native v) "batch" :: required
      required := Name.str (Name.str `Dsa.Native v) "batched_signing" :: required
    if variants.contains "SlhDsaShake256f" then
      required := `Dsa.Native.SlhDsaShake256f.all_tree_bits ::
        `Dsa.Native.SlhDsaShake256f.verifier_tree ::
        `Dsa.Native.SlhDsaShake256f.batched_tree :: required
    required := required ++ [
      `Dsa.Native.SlhWrapper.domains, `Dsa.Native.SlhWrapper.key_generation,
      `Dsa.Native.SlhWrapper.raw_keys, `Dsa.Native.SlhWrapper.checked_import, `Dsa.Native.SlhWrapper.framing,
      `Dsa.Native.SlhWrapper.deterministic, `Dsa.Native.SlhWrapper.randomized,
      `Dsa.Native.SlhWrapper.before_draw, `Dsa.Native.SlhWrapper.draw_failure,
      `Dsa.Native.SlhWrapper.verification, `Dsa.Native.SlhWrapper.refines, `Dsa.Native.SlhWrapper.outcomes,
      `Dsa.Native.Slh.Construction.write_slot, `Dsa.Native.Slh.Construction.record_eq,
      `Dsa.Native.Slh.Construction.push_eq, `Dsa.Native.Slh.Construction.build_by,
      `Dsa.Native.Slh.Construction.selected_eq, `Dsa.Native.Slh.Construction.root_dispatch,
      `Dsa.Native.Slh.Construction.checked_iff, `Dsa.Native.Slh.Construction.generated,
      `Dsa.Native.Slh.Construction.encoding, `Dsa.Native.Slh.Construction.prf_independent,
      `Dsa.Native.Slh.Construction.shared_width, `Dsa.Native.Slh.Construction.ready,
      `Dsa.Native.Slh.Construction.scalar, `Dsa.Native.Slh.Construction.cached_eq,
      `Dsa.Native.Slh.Construction.fors_eq, `Dsa.Native.Slh.Construction.layers_eq,
      `Dsa.Native.Slh.Construction.sign_eq, `Dsa.Native.Slh.Construction.signed,
      `Dsa.Native.Slh.Verify.guards, `Dsa.Native.Slh.Verify.boundary, `Dsa.Native.Slh.Verify.rejected,
      `Dsa.Native.Slh.Verify.consume, `Dsa.Native.Slh.Verify.zip_sizes, `Dsa.Native.Slh.Verify.paths_eq,
      `Dsa.Native.Slh.Verify.climb_eq, `Dsa.Native.Slh.Verify.forest_eq, `Dsa.Native.Slh.Verify.walk_eq,
      `Dsa.Native.Slh.Verify.recover_eq, `Dsa.Native.Slh.Verify.layers_eq,
      `Dsa.Native.Slh.Verify.verdict_eq, `Dsa.Native.Slh.Verify.imported,
      `Dsa.Native.Slh.Wire.consume, `Dsa.Native.Slh.Wire.packet, `Dsa.Native.Slh.Engine.digest_split,
      `Dsa.Native.Slh.Engine.layout, `Dsa.Native.Slh.Engine.public_recovery,
      `Dsa.Native.Slh.Engine.consistent, `Dsa.Native.Slh.Engine.correct,
      `Dsa.Native.Slh.Cache.size, `Dsa.Native.Slh.Cache.construction, `Dsa.Native.Slh.Cache.siblings,
      `Dsa.Native.Slh.Cache.prepared, `Dsa.Native.Slh.Cache.sign_eq,
      `Dsa.Native.Slh.Engine.prepare_iff, `Dsa.Native.Slh.Engine.generated_ready,
      `Dsa.Native.Slh.Engine.cached_parts, `Dsa.Native.Slh.Engine.prepared_sign,
      `Dsa.Native.SlhWrapper.prepared,
      `Dsa.Native.Slh.Effects.copied, `Dsa.Native.Slh.Effects.cache_state,
      `Dsa.Native.Slh.Effects.root_mismatch, `Dsa.Native.Slh.Effects.sign_bytes,
      `Dsa.Native.Slh.Effects.rejected, `Dsa.Native.Slh.Effects.failed_draw,
      `Dsa.Native.SlhLink.step_append, `Dsa.Native.SlhLink.index_word, `Dsa.Native.SlhLink.mask_mod,
      `Dsa.Native.Slh.Address.size, `Dsa.Native.Slh.Address.injective,
      `Dsa.Native.Slh.fors_read_bound, `Dsa.Native.Slh.fors_block,
      `Dsa.Native.Slh.checksum_bound, `Dsa.Native.Slh.digits_spec,
      `Dsa.Native.Slh.Wots.walk_split, `Dsa.Native.Slh.Wots.recover_sign,
      `Dsa.Native.Slh.Tree.build, `Dsa.Native.Slh.Tree.build_climb,
      `Dsa.Native.Slh.Fors.recover, `Dsa.Native.Slh.Hypertree.recover,
      `Dsa.Native.Slh.roundtrip,
      `Dsa.Native.Slh.Batch.layout, `Dsa.Native.Slh.Batch.lane_byte, `Dsa.Native.Slh.Batch.pack_eq,
      `Dsa.Native.Slh.Batch.selected_eq,
      `Dsa.Native.Slh.Batch.short_hashes, `Dsa.Native.Slh.Batch.tails,
      `Dsa.Native.Slh.Batch.ordered_ops, `Dsa.Native.Slh.Batch.stream_eq,
      `Dsa.Native.Slh.Batch.tweak_eq, `Dsa.Native.Slh.Batch.hash_contract, `Dsa.Native.Slh.Batch.signing,
      `Dsa.Native.Slh.Schedule.advance_eq, `Dsa.Native.Slh.Schedule.drain_eq,
      `Dsa.Native.Slh.Schedule.refill_eq, `Dsa.Native.Slh.Schedule.window_eq,
      `Dsa.Native.Slh.Schedule.recover_eq, `Dsa.Native.Slh.Schedule.positions_eq,
      `Dsa.Native.Slh.Schedule.signing_eq, `Dsa.Native.Slh.Schedule.leaf_eq,
      `Dsa.Native.Slh.Schedule.group_eq, `Dsa.Native.Slh.Schedule.cached_leaf,
      `Dsa.Native.Slh.Schedule.grouped_roots,
      `Dsa.Native.Slh.Live.pushed, `Dsa.Native.Slh.Live.compact_eq, `Dsa.Native.Slh.Live.compact_bound,
      `Dsa.Native.Slh.Live.destinations, `Dsa.Native.Slh.Live.lane_index, `Dsa.Native.Slh.Live.active_next,
      `Dsa.Native.Slh.Live.issued, `Dsa.Native.Slh.Live.drained, `Dsa.Native.Slh.Live.scanned,
      `Dsa.Native.Slh.Live.ordered, `Dsa.Native.Slh.Live.packed_eq, `Dsa.Native.Slh.Live.windows_eq,
      `Dsa.Native.Slh.Live.checksum_tail, `Dsa.Native.Slh.Live.recover_eq,
      `Dsa.Native.Slh.Live.wire_prefix, `Dsa.Native.Slh.Live.group_bytes, `Dsa.Native.Slh.Live.flat_wire,
      `Dsa.Native.Slh.Live.stride, `Dsa.Native.Slh.Live.climb_eq, `Dsa.Native.Slh.Live.group_eq,
      `Dsa.Native.Slh.Live.groups_eq, `Dsa.Native.Slh.Live.layers_eq, `Dsa.Native.Slh.Live.roots_eq,
      `Dsa.Native.Slh.Live.verify_eq, `Dsa.Native.Slh.Live.selected]
  let count ← LeanCrypto.audit [`Dsa.Native, `Dsa.Ml.Arithmetic, `LeanCrypto] required
  IO.println s!"{variants}: {required.length} required native theorems, {count} declarations audited"

def main (variants : List String) : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := `Dsa.Native.TraitComposition :: `LeanCrypto.Audit :: variants.map (Name.str `Dsa.Native)
  let modules := if variants.any (·.startsWith "Ml") then `Dsa.Native.MlStreams :: modules else modules
  let env ← importModules (modules.toArray.map fun name => { module := name }) {}
  (audit variants).toIO' { fileName := "Dsa/Native/Audit.lean", fileMap := default } { env }

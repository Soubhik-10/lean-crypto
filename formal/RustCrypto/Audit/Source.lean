module
import all LeanSphincs.Funs
import all RustCrypto.Hash.Statement
import all RustCrypto.Fors.Signing.Secrets
import all RustCrypto.Fors.Signing.Opening
import all RustCrypto.Hash.ContextFrame
import all RustCrypto.Keygen.KeyGen
import all RustCrypto.Tree.Cache.Model
import all RustCrypto.Tree.Cache.Leaf
import all RustCrypto.Tree.Cache.LeafLoop
import all RustCrypto.Tree.Cache.ParentBody
import all RustCrypto.Tree.Cache.Update
import all RustCrypto.Tree.Cache.ParentLoop
import all RustCrypto.Tree.Cache.LevelsBody
import all RustCrypto.Tree.Cache.LevelsLoop
import all RustCrypto.Tree.Cache.Surrogates
import all RustCrypto.Tree.Cache.New
import all RustCrypto.Tree.Cache.PathIndex
import all RustCrypto.Tree.Cache.Path
import all RustCrypto.Verification.Message.Bridge
import all RustCrypto.Verification.Message.Full
import all RustCrypto.Verification.Message.IndexBridge
import all RustCrypto.Verification.Message.IndexMachine
import all RustCrypto.Verification.Layer.Input
import all RustCrypto.Verification.Layer.Index
import all RustCrypto.Verification.Layer.Model
import all RustCrypto.Verification.Layer.Short
import all LeanSphincs.Types
import all LeanSphincs.TypesExternal
import all LeanSphincs.FunsExternal
import all RustCrypto.Common.Chunks
import all RustCrypto.Models.Simd
import all RustCrypto.Models.Compat
import all RustCrypto.Models.Parser
import all RustCrypto.Hash.Core
import all RustCrypto.Hash.Secrets
import all RustCrypto.Hash.Primitives
import all RustCrypto.Verification.Core
import all RustCrypto.Serialization.Writer
import all RustCrypto.Wots.Encoding.Codeword
import all RustCrypto.Wots.Encoding.CodewordBridge
import all RustCrypto.Wots.Chain
import all RustCrypto.Wots.Encoding.CounterSearch
import all RustCrypto.Common.ByteBridge
import all RustCrypto.Serialization.ReadBytes
import all RustCrypto.Serialization.WriteBytes
import all RustCrypto.Common.ByteRelations
import all RustCrypto.Signing.Bytes
import all RustCrypto.Tree.Climb
import all RustCrypto.Wots.Source
import all RustCrypto.Hash.AddressBridge
import all RustCrypto.Serialization.Parser
import all RustCrypto.Serialization.SignatureFields
import all RustCrypto.Serialization.Index
import all RustCrypto.Hash.TweakableBridge
import all RustCrypto.Wots.ChainOrder
import all RustCrypto.Wots.Ethlib
import all RustCrypto.Hash.DomainFrame
import all RustCrypto.Wots.Prf
import all RustCrypto.Wots.PublicLeafBridge
import all RustCrypto.Wots.Signing.Source
import all RustCrypto.Wots.Signing.Bridge
import all RustCrypto.Wots.Encoding.EncodingBridge
import all RustCrypto.Wots.Encoding.CounterBridge
import all RustCrypto.Wots.Encoding.SearchBridge
import all RustCrypto.Wots.Signing.Full
import all RustCrypto.Tree.ParentBridge
import all RustCrypto.Tree.Primitives
import all RustCrypto.Fors.Positions
import all RustCrypto.Fors.Primitives
import all RustCrypto.Tree.ClimbBridge
import all RustCrypto.Fors.Climb
import all RustCrypto.Fors.Window
import all RustCrypto.Fors.Digest
import all RustCrypto.Fors.DigestBridge
import all RustCrypto.Tree.Build.Finish
import all RustCrypto.Tree.Build.Root
import all RustCrypto.Tree.Build.RootBridge
import all RustCrypto.Tree.Build.FinishPath
import all RustCrypto.Tree.Build.Coverage
import all RustCrypto.Tree.Build.PathPatch
import all RustCrypto.Tree.Build.Path
import all RustCrypto.Tree.Build.RootCoverage
import all RustCrypto.Common.OrderedPrefix
import all RustCrypto.Fors.Signing.Core
import all RustCrypto.Fors.Signing.Loop
import all RustCrypto.Fors.Signing.Full
import all RustCrypto.Fors.Scalar.Bytes
import all RustCrypto.Fors.Scalar.Layout
import all RustCrypto.Tree.ClimbShort
import all RustCrypto.Wots.Recovery.Model
import all RustCrypto.Wots.Recovery.Layout
import all RustCrypto.Wots.Recovery.Canonical
import all RustCrypto.Wots.Encoding.CounterBytes
import all RustCrypto.Wots.Encoding.Read
import all RustCrypto.Wots.Backend
import all RustCrypto.Wots.Entry
import all RustCrypto.Formatting.Numeric
import all RustCrypto.Formatting.Laws
import all RustCrypto.Formatting.Template
import all RustCrypto.Formatting.Source
import all RustCrypto.Formatting.Output
import all RustCrypto.Correctness.Merkle
import all RustCrypto.Correctness.Trees
import all RustCrypto.Verification.Model
import all RustCrypto.Verification.Index
import all RustCrypto.Verification.Compare
import all RustCrypto.Verification.Api
import all RustCrypto.Verification.Decoded
import all RustCrypto.Verification.Root.Model
import all RustCrypto.Signing.Full.Path
import all RustCrypto.Signing.Full.Constants
import all RustCrypto.Signing.Full.Model
import all RustCrypto.Signing.Full.Buffer
import all RustCrypto.Signing.Full.Failure
import all RustCrypto.Signing.Full.SelectPath
import all RustCrypto.Signing.Full.Success
import all RustCrypto.Signing.Full.Loop
import all RustCrypto.Signing.Randomizer
import all RustCrypto.Signing.Full.Public
import all RustCrypto.Signing.Full.Core
import all RustCrypto.Correctness.Wots
import all Statement.LeanSphincs
import all RustCrypto.Correctness.Signing.Inputs
import all RustCrypto.Correctness.Signing.Core
import all RustCrypto.Correctness.Signing.Success
import all RustCrypto.Correctness.Signing.Api
public meta import Lean.Util.CollectAxioms
public meta import Lean.Elab.Command
open Lean Elab Command

run_cmd do
  let env ← getEnv
  let required : List Name := [
    `Batching.KeccakModel.keccak256_bytes,
    `RustCrypto.tree_leaf_fors_stream,
    `RustCrypto.ForsStream.subtree_cursor,
    `RustCrypto.ForsStream.build_tree_secret,
    `RustCrypto.FullSign.sign_with_limit_statement,
    `RustCrypto.FullSign.sign_statement,
    `RustCrypto.FullSign.sign_release,
    `RustCrypto.FullSign.release_layer,
    `RustCrypto.FullSign.runStages_three,
    `RustCrypto.FullSign.default_release,
    `RustCrypto.FullSign.write_path_spec,
    `RustCrypto.FullSign.select_path_spec,
    `RustCrypto.FullSign.stage_spec,
    `RustCrypto.FullSign.loop_spec,
    `RustCrypto.KeyGen.pk_bytes,
    `RustCrypto.FullSign.signature_bytes,
    `RustCrypto.CanonicalCorrectness.generated_key,
    `RustCrypto.CanonicalCorrectness.randomizer_spec,
    `RustCrypto.CanonicalCorrectness.native_sign_success,
    `RustCrypto.CanonicalCorrectness.otsLeaf_findCounter,
    `RustCrypto.CanonicalCorrectness.sign_with_limit_roundtrip_with_contract,
    `RustCrypto.CanonicalCorrectness.sign_roundtrip_with_contract,

    `RustCrypto.CanonicalCorrectness.climb_path,
    `RustCrypto.CanonicalCorrectness.xmss_fold_path,
    `RustCrypto.CanonicalCorrectness.tree_recover_open,
    `RustCrypto.CanonicalCorrectness.fors_recover_sign,
    `RustCrypto.WholeVerifier.recover_root_with_backends,
    `RustCrypto.WholeVerifier.verify_with_recovery,
    `RustCrypto.WholeVerifier.expected_verify_root,
    `RustCrypto.ErrorFormatting.source_display_program,
    `RustCrypto.ErrorFormatting.source_debug_program,
    `RustCrypto.ErrorFormatting.source_clone,
    `RustCrypto.ErrorFormatting.source_equality,
    `RustCrypto.ErrorFormatting.source_equality_iff,
    `RustCrypto.ErrorFormatting.source_eq_assertion,
    `RustCrypto.ErrorFormatting.randomizer_debug_program,
    `RustCrypto.ErrorFormatting.randomizer_display_program,
    `RustCrypto.ErrorFormatting.different_errors,
    `RustCrypto.ErrorFormatting.source_error_debug,
    `RustCrypto.ErrorFormatting.source_error_display,
    `RustCrypto.ErrorFormatting.display_output,
    `RustCrypto.ErrorFormatting.debug_output,
    `RustCrypto.ErrorFormatting.debug_pretty_output,
    `RustCrypto.ErrorFormatting.display_partial_writer_failure,
    `RustCrypto.ErrorFormatting.debug_partial_writer_failure,
    `RustCrypto.ErrorFormatting.source_display_prefix_error,

    `RustCrypto.WholeVerifier.public_fields,
    `RustCrypto.WholeVerifier.packed_bytes,
    `RustCrypto.WholeVerifier.layer_root_decoded,
    `RustCrypto.Layout.canonical_recover_bytes,
    `RustCrypto.LayerInput.take_layer_typed_spec,
    `RustCrypto.LayerInput.recover_layer_with_backend,
    `RustCrypto.LayerInput.recover_layer_short_with_backend,
    `RustCrypto.LayerInput.recover_layer_total_with_backend,
    `RustCrypto.MessageHashBridge.message_digest_keccak_spec,
    `RustCrypto.MessageHashBridge.randomizer_statement_spec,
    `RustCrypto.Randomizer.next_randomizer_spec,
    `RustCrypto.Randomizer.find_randomizer_statement_spec,
    `RustCrypto.MessageHashBridge.message_input,
    `RustCrypto.MessageHashBridge.message_digest_statement_spec,
    `RustCrypto.MessageHashBridge.digest_index_native,
    `RustCrypto.MessageHashBridge.digest_index_spec,
    `RustCrypto.MessageHashBridge.masked_tree_val,
    `RustCrypto.MessageHashBridge.merge_index_spec,

    `RustCrypto.TopCache.new_statement_spec,
    `RustCrypto.TopCache.root_statement_spec,
    `RustCrypto.TopCache.path_statement_spec,
    `RustCrypto.TopCache.top_root_statement_spec,
    `RustCrypto.TopCache.surrogate_loop_spec,
    `RustCrypto.TopCache.leaf_loop_spec,
    `RustCrypto.TopCache.parent_loop_spec,
    `RustCrypto.TopCache.levels_loop_spec,
    `RustCrypto.TopCache.heap_path_index,

    `RustCrypto.ContextFrame.context_frame_spec,
    `RustCrypto.ContextFrame.set_tree_frame_spec,
    `RustCrypto.KeyGen.max_tree_height_spec,
    `RustCrypto.KeyGen.key_gen_statement,
    `RustCrypto.KeyGen.keygen_fields,
    `RustCrypto.WotsEthlib.sign_statement,
    `RustCrypto.WotsEthlib.sign_output_length,
    `RustCrypto.BuildRoot.build_xmss_statement,
    `RustCrypto.BuildRoot.build_xmss_path_statement,
    `RustCrypto.ForsSigning.tree_open_statement,
    `RustCrypto.SigningBytes.expand_key_spec,
    `RustCrypto.WotsRecover.counter_bytes_roundtrip,
    `RustCrypto.WotsRecover.encode_counter_spec,
    `RustCrypto.WotsRecover.codeword_native_spec,
    `RustCrypto.WotsRecover.entry_with_backend,
    `RustCrypto.WotsRecover.walk_end_spec,
    `RustCrypto.WotsRecover.digit_relation_of_values,
    `RustCrypto.WotsRecover.ends_before_succ,
    `RustCrypto.WotsRecover.canonical_ends,
    `RustCrypto.WotsRecover.expectedLeaf_full,
    `RustCrypto.WotsRecover.entry_full_with_backend,
    `RustCrypto.WotsRecover.ends_full,
    `RustCrypto.ForsBatch.nodeAt_val,
    `RustCrypto.ForsBatch.nativeOpening_eq,
    `RustCrypto.ForsForest.openingAt_drop,
    `RustCrypto.ForsForest.recover_fors_of_trees,
    `RustCrypto.ForsForest.recover_fors_of_short_trees,
    `RustCrypto.ClimbBridge.recover_key_failure,
    `RustCrypto.ClimbBridge.climb_key_short_spec,
    `RustCrypto.ForsPrimitives.start_reader,
    `RustCrypto.ForsSigning.body_spec,
    `RustCrypto.ForsSigning.loop_spec,
    `RustCrypto.ForsSigning.encoded_length,
    `RustCrypto.ForsSigning.encoded_full,
    `RustCrypto.ForsSigning.roots_full,
    `RustCrypto.ForsSigning.sign_statement,
    `RustCrypto.OrderedPrefix.replace_next,
    `RustCrypto.BuildRoot.tree_levels_root,
    `RustCrypto.BuildRoot.tree_levels_at,
    `RustCrypto.BuildRoot.build_xmss_with_path,
    `RustCrypto.ForsSigning.open_recursive,
    `RustCrypto.BuildRoot.positioned_xmss_parent,
    `RustCrypto.ForsDigest.window_field_eq,
    `RustCrypto.ForsDigest.leaf_position_spec,
    `RustCrypto.ForsDigest.leaf_position_statement_spec,
    `RustCrypto.BuildRoot.finish_spec,
    `RustCrypto.BuildRoot.build_subtree_root_spec,
    `RustCrypto.BuildRoot.finish_path_spec,
    `RustCrypto.BuildRoot.subtree_path,
    `RustCrypto.BuildRoot.patch_full_path,
    `RustCrypto.BuildRoot.sibling_in_range,
    `RustCrypto.WotsEthlib.public_leaf_statement,
    `RustCrypto.BuildRoot.xmss_parent_statement,
    `RustCrypto.ForsPositions.position_shift_spec,
    `RustCrypto.ForsPrimitives.leaf_statement,
    `RustCrypto.ForsPrimitives.parent_statement,
    `RustCrypto.TreePrimitives.climb_xmss_statement,
    `RustCrypto.ClimbBridge.parent_step_native,
    `RustCrypto.ForsBatch.recover_tree_native,
    `RustParser.is_empty_eq,
    `RustParser.new_eq,
    `RustParser.take_success,
    `RustParser.take_failure,
    `RustParser.take_total,
    `RustParser.successful_read_conserves_bytes,
    `RustParser.successful_read_length,
    `RustParser.take_zero,
    `RustIndex.take_layer8_spec,
    `RustIndex.take_layer10_spec,
    `RustIndex.layer_heights_eq,
    `RustIndex.take_layer_production_spec,
    `RustCrypto.context_new_spec,
    `RustCrypto.set_tree_spec,
    `RustCrypto.set_domain_spec,
    `RustCrypto.set_position_spec,
    `RustCrypto.accumulator_spec,
    `RustCrypto.truncate_spec,
    `RustCrypto.node_input_spec,
    `RustCrypto.parent_input_spec,
    `RustCrypto.hash_context_secrets_spec,
    `RustCrypto.secret_reader_take_spec,
    `RustCrypto.secret_reader_take_digest,
    `RustCrypto.hash_node_spec,
    `RustCrypto.hash_parent_spec,
    `RustCrypto.encode_spec,
    `RustCrypto.message_digest_spec,
    `RustCrypto.Writer.write_nodes_spec,
    `RustCrypto.Layout.read_at,
    `RustCrypto.Layout.signature_fields,
    `RustCrypto.Verifier.wrong_length_rejected,
    `RustCrypto.Verifier.truncated_randomizer_rejected,
    `RustCrypto.Verifier.failed_recovery_rejected,
    `RustCrypto.Codeword.codeword_spec,
    `RustCrypto.Codeword.codeword_decodeDigest,
    `RustCrypto.WotsChain.walk_chain_spec,
    `RustCrypto.CounterSearch.find_encoding_spec,
    `RustCrypto.ByteBridge.decode_eight,
    `RustCrypto.ByteBridge.encode_eight,
    `RustCrypto.ByteBridge.digest_native,
    `RustCrypto.AddressBridge.be32,
    `RustCrypto.AddressBridge.be64,
    `RustCrypto.SigningBytes.randomizer_spec,
    `RustCrypto.Climb.climb_spec,
    `RustCrypto.WotsSource.chain_secrets_spec,
    `RustCrypto.WotsSource.public_leaf_spec,
    `RustCrypto.AddressBridge.canonical_prefix,
    `RustCrypto.TweakableBridge.digest_statement,
    `RustCrypto.TweakableBridge.hash_node_statement_spec,
    `RustCrypto.WotsSignSource.sign_spec,
    `RustCrypto.WotsSource.streamNode_otsSecrets,
    `RustCrypto.WotsEthlib.walk_statement,
    `RustCrypto.WotsEthlib.key_head_native,
    `RustCrypto.WotsEthlib.find_encoding_statement_spec,
    `RustCrypto.WotsEthlib.sign_collect_statement,
    `RustCrypto.TweakableBridge.hash_parent_statement_spec]
  let simdRequired : List Name := if env.contains `lean_sphincs.hash.batch.hash then [
    `RustCrypto.ShortHash.tail_word_spec,
    `RustCrypto.ShortHash.tail_array_spec,
    `RustCrypto.ShortHash.output_array_spec,
    `RustCrypto.ForsForest.body_short_spec,
    `RustCrypto.ForsForest.short_loop_spec,
    `RustCrypto.ForsForest.recover_trees_short_spec,
    `RustCrypto.ForsForest.recover_fors_short_spec,
    `RustCrypto.ForsForest.recover_fors_total_spec,
    `RustCrypto.ForsForest.clone_spec,
    `RustCrypto.ForsForest.position_array_spec,
    `RustCrypto.ForsForest.first_batch_spec,
    `RustCrypto.ForsForest.openingAt_val,
    `RustCrypto.ForsForest.native_group,
    `RustCrypto.ForsForest.forest_body_spec,
    `RustCrypto.ForsForest.forest_loop_spec,
    `RustCrypto.ForsForest.recover_trees_spec,
    `RustCrypto.ForsForest.roots_before_add,
    `RustCrypto.ForsForest.recover_fors_statement_spec,
    `RustCrypto.ForsBatch.chunk_at,
    `RustCrypto.ForsBatch.sibling_array_spec,
    `RustCrypto.ForsBatch.first_array_spec,
    `RustCrypto.ForsBatch.parent_array_spec,
    `RustCrypto.ForsBatch.batch_body_spec,
    `RustCrypto.ForsBatch.batch_loop_spec,
    `RustCrypto.ForsBatch.recover_batch_spec,
    `RustCrypto.ForsBatch.positioned_prefix,
    `RustCrypto.ForsBatch.leaf_step_native,
    `RustCrypto.ForsBatch.recover_batch_statement_spec,
    `RustCrypto.AppendNodes.append_nodes_spec,
    `RustCrypto.SimdRound.rotate_spec,
    `RustCrypto.Constants.rotation_table_spec,
    `RustCrypto.RoundConstants.round_table_exact_spec,
    `RustCrypto.Permutation.chi_array_spec,
    `RustCrypto.Permutation.permute_ethlib_spec,
    `RustCrypto.ShortHash.hash_58_spec,
    `RustCrypto.ShortHash.hash_76_spec,
    `RustCrypto.ShortHash.hash_58_bytes_spec,
    `RustCrypto.ShortHash.hash_76_bytes_spec,
    `RustCrypto.BatchNodes.hash_nodes_spec,
    `RustCrypto.BatchParents.hash_parents_spec,
    `RustCrypto.BatchPositions.set_positions_spec] else []
  let scalarRequired : List Name := if env.contains `lean_sphincs.hash.batch.hash then [] else [
    `RustCrypto.ForsScalar.body_short_spec,
    `RustCrypto.ForsScalar.short_loop_spec,
    `RustCrypto.ForsScalar.recover_trees_short_spec,
    `RustCrypto.ForsScalar.recover_fors_short_spec,
    `RustCrypto.ForsScalar.recover_fors_total_spec,
    `RustCrypto.ForsScalar.body_spec,
    `RustCrypto.ForsScalar.loop_spec,
    `RustCrypto.ForsScalar.recover_trees_spec,
    `RustCrypto.ForsScalar.roots_before_succ,
    `RustCrypto.ForsScalar.recover_fors_statement_spec]
  let wotsScalarRequired : List Name := if env.contains `lean_sphincs.wots.recover_window then [] else [
    `RustCrypto.WotsRecover.scalar_backend_contract,
    `RustCrypto.WotsRecover.recover_wots_scalar_statement_spec,
    `RustCrypto.WotsRecover.scalar_body_spec,
    `RustCrypto.WotsRecover.scalar_loop_spec,
    `RustCrypto.WotsRecover.scalar_body_short_spec,
    `RustCrypto.WotsRecover.scalar_short_loop_spec,
    `RustCrypto.WotsRecover.scalar_chains_total_spec]
  let wotsAvx2Required : List Name := if env.contains `lean_sphincs.wots.recover_window then [
    `RustCrypto.WotsAvx2.read_window_total_spec,
    `RustCrypto.WotsAvx2.scatter_native,
    `RustCrypto.WotsAvx2.progress_end,
    `RustCrypto.WotsAvx2.recover_group_spec,
    `RustCrypto.WotsAvx2.scan_loop_spec,
    `RustCrypto.WotsAvx2.tail_loop_spec,
    `RustCrypto.WotsAvx2.round_body_spec,
    `RustCrypto.WotsAvx2.recover_window_statement_spec,
    `RustCrypto.WotsAvx2.QueueState.fresh,
    `RustCrypto.WotsAvx2.queue_advance,
    `RustCrypto.WotsAvx2.tail_loops_eq,
    `RustCrypto.WotsRecover.simd_backend_contract,
    `RustCrypto.WotsRecover.recover_wots_simd_statement_spec] else []
  let recoverLayerRequired : List Name := if env.contains `lean_sphincs.wots.recover_window then [
    `RustCrypto.LayerInput.recover_layer_avx2_statement_spec] else [
    `RustCrypto.LayerInput.recover_layer_scalar_statement_spec]
  let width4 := env.contains `lean_sphincs.hash.batch.hash.closure.Insts.CoreOpsFunctionFnMutTupleUsizeu64x4.call_mut
  let wholeVerifierRequired : List Name := if width4 then [
    `RustCrypto.WholeVerifier.recover_root_avx2_contract,
    `RustCrypto.WholeVerifier.verify_avx2_statement] else if env.contains `lean_sphincs.hash.batch.hash then [
    `RustCrypto.WholeVerifier.recover_root_sse2_contract,
    `RustCrypto.WholeVerifier.verify_sse2_statement] else [
    `RustCrypto.WholeVerifier.recover_root_scalar_contract,
    `RustCrypto.WholeVerifier.verify_scalar_statement]
  let signingRequired : List Name := if width4 then [
    `RustCrypto.CanonicalCorrectness.sign_with_limit_roundtrip_avx2,
    `RustCrypto.CanonicalCorrectness.sign_roundtrip_avx2] else if env.contains `lean_sphincs.hash.batch.hash then [
    `RustCrypto.CanonicalCorrectness.sign_with_limit_roundtrip_sse2,
    `RustCrypto.CanonicalCorrectness.sign_roundtrip_sse2] else [
    `RustCrypto.CanonicalCorrectness.sign_with_limit_roundtrip_scalar,
    `RustCrypto.CanonicalCorrectness.sign_roundtrip_scalar]
  for requiredName in (required ++ simdRequired ++ scalarRequired ++ wotsScalarRequired ++ wotsAvx2Required ++ recoverLayerRequired ++ wholeVerifierRequired ++ signingRequired) do
    match env.find? requiredName with
    | some (.thmInfo _) => pure ()
    | _ => throwError "required correctness theorem missing: {requiredName}"
  let mut count : Nat := 0
  for (declName, info) in env.constants.toList do
    if [`lean_sphincs, `RustCrypto, `RustParser, `RustIndex, `Batching.KeccakModel].any (·.isPrefixOf declName) then
      if info.isAxiom then throwError "unexpected dependency {declName}: declared assumption"
      else
        let dependencies ← collectAxioms declName
        dependencies.forM fun dependency => do
          unless [`propext, `Classical.choice, `Quot.sound].contains dependency do
            throwError "unexpected dependency {dependency} in {declName}"
        count := count + 1
  logInfo m!"audited {count} source-derived declarations"

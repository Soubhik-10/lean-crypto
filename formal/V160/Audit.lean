module
import all V160.Semantics
import all V160.Encoding
import all V160.Digest
import all V160.Verify
import all V160.Roots
import all V160.Chains
import all V160.Openings
import all V160.Layers
import all V160.Roundtrip
import all V160.Adapter
import all Adapters.V160
import all LeanCrypto.Bytes
import all LeanCrypto.BigEndian
import all LeanCrypto.Merkle
import all LeanCrypto.Signature
import all LeanSphincs.TypesExternal
import all LeanSphincs.Types
import all LeanSphincs.FunsExternal
import all LeanSphincs.Funs
import all LeanSphincs.Contracts
import all LeanSphincs.Index
import all LeanSphincs.Hash
import all LeanSphincs.Signer
import all LeanSphincs.Wots
import all LeanSphincs.Counter
import all LeanSphincs.Randomizer
import all LeanSphincs.PublicKey
import all LeanSphincs.Path
import all LeanSphincs.Layer
import all LeanSphincs.Exhaustion
import all LeanSphincs.Cache
import all LeanSphincs.Parent
import all LeanSphincs.Climb
import all LeanSphincs.Walk
import all LeanSphincs.RecoverChains
import all LeanSphincs.RecoverWots
import all LeanSphincs.RecoverLayer
import all LeanSphincs.ForsClimb
import all LeanSphincs.RecoverFors
import all LeanSphincs.Verifier
import all LeanSphincs.PublicLeaf
import all LeanSphincs.BuildTop
import all LeanSphincs.Standalone
import all LeanSphincs.SignWots
import all LeanSphincs.SignLayer
import all LeanSphincs.SignFors
import all LeanSphincs.SignPrepared
import all LeanSphincs.Fork
import all LeanSphincs.ForkSigner
import all LeanSphincs.Parallel
import all RustCrypto.Common.ByteBridge
import all RustCrypto.Serialization.ReadBytes
import all RustCrypto.Common.ByteRelations
import all RustCrypto.Hash.Statement
import all Batching.Keccak
import all Implementation.Shake256
import all RustCrypto.Models.Parser
import all RustCrypto.Models.Simd
import all RustCrypto.Models.Compat
import all RustCrypto.Common.Chunks
meta import Lean.Elab.Command
meta import Lean.Util.CollectAxioms

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let required : List Name := [
    `V160.parameters, `V160.frame_eq, `V160.address_eq, `V160.position_eq,
    `V160.key_roundtrip, `V160.message_roundtrip, `V160.signature_roundtrip,
    `V160.layer_roundtrip, `V160.chunks_eq, `V160.digest_eq, `V160.fors_eq,
    `V160.wots_eq, `V160.layer_eq, `V160.verify_slices,
    `V160.climb_path, `V160.wots_roundtrip, `V160.fors_roundtrip, `V160.signed_layer,
    `V160.adapter_verify, `V160.adapter_input, `V160.sign_verify, `V160.keygen_fields, `V160.sign_erasure,
    `V160.Source.parameters, `V160.Source.read_field,
    `V160.Source.digest_bytes, `V160.Source.randomizer_bytes, `V160.Source.codeword,
    `V160.Source.digest_index, `V160.Source.fors_position, `V160.Source.expand_key,
    `V160.Source.find_encoding, `V160.Source.find_randomizer, `V160.Source.randomizer_exhausted,
    `V160.Source.cached_public_key, `V160.Source.write_path, `V160.Source.set_tree, `V160.Source.encoding_address,
    `V160.Source.layer_position, `V160.Source.wots_exhausted, `V160.Source.counter_exhausted,
    `V160.Source.write_top_path, `V160.Source.domain_address, `V160.Source.set_position,
    `V160.Source.hash_parent, `V160.Source.climb_path_bytes, `V160.Source.hash_node,
    `V160.Source.walk_chain, `V160.Source.recover_chains, `V160.Source.recover_wots,
    `V160.Source.recover_layer, `V160.Source.climb_fors, `V160.Source.recover_fors,
    `V160.Source.take_secret, `V160.Source.public_leaf, `V160.Source.kept_leaf,
    `V160.Source.top_root, `V160.Source.standalone_key, `V160.Source.build_top_cache,
    `V160.Source.cached_keygen, `V160.Source.standalone_keygen,
    `V160.Source.prepared_keygen, `V160.Source.xmss_path, `V160.Source.chain_secrets,
    `V160.Source.sign_wots, `V160.Source.sign_layer, `V160.Source.sign_layers,
    `V160.Source.sign_fors, `V160.Source.sign_prepared, `V160.Source.cached_sign,
    `V160.Source.sign_reference, `V160.Source.signing_roundtrip,
    `V160.Source.fork_partition, `V160.Source.fork_xmss_path, `V160.Source.fork_eq_serial,
    `V160.Source.Parallel.counter_exhausted, `V160.Source.Parallel.sign_layers,
    `V160.Source.Parallel.cached_sign, `V160.Source.sign_parallel_eq_cached,
    `V160.Source.sign_parallel_eq_one_shot,
    `V160.Source.verify_reference, `V160.Source.verify_signed,
    `V160.Source.cached_eq_one_shot, `V160.Source.wrong_length, `V160.Source.verify_api]
  for declName in required do
    match env.find? declName with
    | some (.thmInfo _) => pure ()
    | _ => throwError "missing required 160-v1 theorem {declName}"
  let mut count : Nat := 0
  for (declName, info) in env.constants.toList do
    if [`V160, `Adapters.V160, `LeanCrypto, `lean_sphincs.v160,
        `Implementation.Shake256, `RustParser, `RustCrypto, `Batching.KeccakModel].any
        (·.isPrefixOf (privateToUserName declName)) then
      if info.isAxiom then throwError "unexpected assumption {declName}"
      for dep in ← collectAxioms declName do
        unless [`propext, `Classical.choice, `Quot.sound].contains dep do
          throwError "unexpected dependency {dep} in {declName}"
      count := count + 1
  if let some path ← IO.getEnv "LEAN_COVERAGE_AUDIT" then
    let file : System.FilePath := ⟨path⟩
    unless file.isAbsolute do throwError "expected an absolute audit output path"
    IO.FS.withFile file .append fun stream => do
      for declName in required do stream.putStrLn (toString declName)
  logInfo m!"audited {count} declarations for 160-v1"

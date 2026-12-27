module
import all V160.Production
import all V160.ProductionLanes
import all V160.Reader
import all V160.ProductionFors
import all V160.ForsEncoding
import all SharedShake.Optimized
import all SharedShake.Contracts
import all SharedShake.Rust
import all LeanCrypto.Shake
import all Dsa.Native.SlhTree
import all FastKeccak.Access
import all FastKeccak.Dispatch
import all FastKeccak.Contracts
import all FastKeccak.Rust
import all Batching.Keccak
import all Batching.Bytes
import all Batching.Constants
import all RustCrypto.Hash.Statement
meta import Lean.Elab.Command
meta import LeanCrypto.Audit

open Lean Elab Command

run_cmd do
  let count ← liftCoreM <| LeanCrypto.audit [`V160.Production, `FastKeccak, `Batching.Bytes,
      `Batching.Constants, `Batching.KeccakModel, `SharedShake, `LeanCrypto.Shake, `Dsa.Native.Slh.Tree] [
    `V160.Production.Reader.output_eq, `V160.Production.Reader.init, `V160.Production.Reader.next,
    `V160.Production.Reader.expansion, `V160.Production.Reader.wots, `V160.Production.Reader.fors,
    `V160.Production.Reader.expanded, `V160.Production.Reader.be32_bytes, `V160.Production.Reader.address_bytes,
    `V160.Production.reader_prefix, `V160.Production.wots_groups,
    `V160.Production.shared_key, `V160.Production.shared_sign,
    `V160.Production.Fors.merge, `V160.Production.Fors.stack, `V160.Production.Fors.tree,
    `V160.Production.Fors.node_bytes, `V160.Production.Fors.hash_bytes, `V160.Production.Fors.opening,
    `V160.Production.Fors.encode_eq, `V160.Production.Fors.encoded_length,
    `V160.Production.Fors.grouped_eq, `V160.Production.Fors.shared_entries,
    `FastKeccak.call_contracts, `FastKeccak.native_exception, `FastKeccak.kernel_bytes,
    `FastKeccak.portable_node, `FastKeccak.lane_order, `FastKeccak.fallback_layout,
    `V160.Production.widths, `V160.Production.node_lane, `V160.Production.parent_lane,
    `V160.Production.prefix_preserved, `V160.Production.overlay,
    `V160.Production.load_message, `V160.Production.message_lane,
    `V160.Production.ordered, `V160.Production.partial_batches,
    `V160.Production.node_step, `V160.Production.step_eq,
    `V160.Production.same_answer, `V160.Production.execute_eq,
    `V160.Production.message_hash, `V160.Production.counter_hash,
    `V160.Production.candidate_order, `V160.Production.first_candidate, `V160.Production.code_lane,
    `V160.Production.fork, `V160.Production.generated, `V160.Production.verifier,
    `V160.Production.detailed, `V160.Production.cached, `V160.Production.repeated, `V160.Production.success]
  logInfo m!"audited production 160-v1 ({count} declarations)"

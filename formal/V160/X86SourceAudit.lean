module
import all X86Source
import all X86Selection
import all V160.X86Search
import all X86Lanes
import all X86Paths
meta import Lean.Elab.Command
meta import LeanCrypto.Audit

open Lean Elab Command

run_cmd do
  let count ← liftCoreM <| LeanCrypto.audit [`V160.X86] [
    `V160.X86.first_hit, `V160.X86.full_groups, `V160.X86.counter_inputs,
    `V160.X86.find_randomizer, `V160.X86.find_encoding, `V160.X86.error_priority,
    `V160.X86.batch_order, `V160.X86.batch_bounds, `V160.X86.lane_steps,
    `V160.X86.merge_bit, `V160.X86.parent_order, `V160.X86.step_index,
    `V160.X86.crossing, `V160.X86.active_grows, `V160.X86.recover_group,
    `V160.X86.dispatch_order, `V160.X86.trace_eq, `V160.X86.hash_nodes,
    `V160.X86.hash_parents, `V160.X86.chain_end, `V160.X86.chain_ends,
    `V160.X86.public_leaf, `V160.X86.keygen_eq, `V160.X86.sign_fors,
    `V160.X86.recover_fors, `V160.X86.prepared_eq, `V160.X86.one_shot,
    `V160.X86.recover_window, `V160.X86.recover_wots, `V160.X86.verify_layer,
    `V160.X86.verifier_eq, `V160.X86.arbitrary_slice,
    `V160.X86.Selected.configuration, `V160.X86.Selected.standalone,
    `V160.X86.Selected.cached, `V160.X86.Selected.sign_detailed, `V160.X86.Selected.verification]
  logInfo m!"audited x86 source ({count} declarations)"

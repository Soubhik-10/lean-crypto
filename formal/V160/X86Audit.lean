module
import all V160.X86Config
import all V160.X86Search
meta import Lean.Elab.Command
meta import LeanCrypto.Audit

open Lean Elab Command

run_cmd do
  let count ← liftCoreM <| LeanCrypto.audit [`V160.X86] [
    `V160.X86.source_parameters, `V160.X86.full_groups, `V160.X86.counter_lane,
    `V160.X86.counter_inputs, `V160.X86.randomizer_lane, `V160.X86.first_hit,
    `V160.X86.find_encoding, `V160.X86.find_randomizer, `V160.X86.layer_priority,
    `V160.X86.error_priority, `V160.X86.scalar_sign]
  logInfo m!"audited x86 search ({count} declarations)"

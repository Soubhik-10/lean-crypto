module
import all FacadeBindings
import all Facade
meta import Lean.Elab.Command
meta import LeanCrypto.Audit

open Lean Elab Command

run_cmd do
  let count ← liftCoreM <| LeanCrypto.audit [`lean_crypto, `V160.Facade] [
    `V160.Facade.scheme_tags, `V160.Facade.key_bytes, `V160.Facade.sign_exact,
    `V160.Facade.generated_sign, `V160.Facade.verify_exact, `V160.Facade.reject_length,
    `V160.Facade.adapter, `V160.Facade.roundtrip]
  logInfo m!"audited 160-v1 facade ({count} declarations)"

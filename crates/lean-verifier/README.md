# lean-verifier

Independent native verification of leanVM's `bindings-v0.23.0-beta.2` aggregate
format, pinned to `f0e952ad405402a2b092b39ba744c1efa8481ded`. The crate uses
`no_std` with `alloc`; its sole runtime dependency is Alloy primitives. The
reference compiler and prover are development dependencies.

The current format replaces the earlier encoding outright. It carries a fixed
23-coordinate deferred point, its claimed field value and the remaining VM proof
bytes. Claims are supplied separately as strictly sorted, distinct 36-byte
key/message pairs for XMSS and SPHINCS, plus an optional 32-byte DA root.

`Verifier::new` accepts only the pinned program's 8,388,608 stacked words and
checks its fingerprint before preparing evaluation tables. Reuse that context.
`AggregateProof::from_bytes` only decodes the deferred prefix; call
`Verifier::verify` to authenticate the complete proof against expected claims.
The verifier binds the reference's per-claim field-cell hashes, both list digests,
DA digest and deferred claim into the public statement, checks the VM proof, then
checks the deferred value. Failed VM proofs do not buy a deferred evaluation.

The VM implementation follows the reference source, adapted for `core`/`alloc`
and Alloy hashing. Prover replay and standalone Keccak-component verification
are omitted. Merkle leaf and program hashing stream their inputs without a
temporary concatenated byte vector. The source pin and hashes are recorded in
[`reference.json`](reference.json).

Generate the required program data with the development-only exporter:

```sh
cargo run -p lean-verifier --release --example export_program -- program.bin
```

Consumers can deserialize those little-endian words and pass them to
`Verifier::new`; no compiler or prover is needed at runtime. Bound untrusted
proof lengths and claim counts before constructing verification inputs.

```sh
cargo test -p lean-verifier --release -- --test-threads=1
cargo check -p lean-verifier --lib --no-default-features
```

Tests compare valid proofs at every supported rate, recursive merge/pruning,
both schemes, DA binding, malformed proofs and wrong claims with the pinned
reference. Historical wire theorems for the replaced transport do not certify
this encoding; the current mathematical model and kernel checks are separate
from a source-refinement proof of this port.

The VM proof job uses the upstream proof port at
`eb5b5e0769f98e7a8f5523c9d238cf7096fe333a`. It checks that the mathematical
statement, guest source, guest compiler and native verifier match the release
before generating the guest with the release's Rust code.

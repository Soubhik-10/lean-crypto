# lean-verifier

Independent native verification of leanVM's `bindings-v0.23.0-beta.3` aggregate
format, pinned to `c61a17c4349fc810cb3715cf6d7ae71a871da365`. The crate uses
`no_std` with `alloc`; its sole runtime dependency is Alloy primitives. The
reference compiler and prover are development dependencies.

The proof contains a 23-coordinate deferred point, its claimed field value and
the remaining VM proof bytes. Claims are supplied separately as strictly sorted,
distinct 36-byte key/message pairs for XMSS and SPHINCS, plus an optional
32-byte DA root.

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
reference. The [VM proofs](../../formal/README.md#aggregate-verifier) cover
the mathematical model. The Rust verifier has no source certificate.

## Validation and benchmarks

The [aggregate verifier results](../../benchmarks/README.md#historical-aggregation-results)
and [raw measurements](../../benchmarks/data/verifier-2026-11-23.json) use the
pre-beta.3 proof format at `84780fb`.

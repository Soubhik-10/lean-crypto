# lean-verifier

Independent native verification of leanVM aggregate protocol 13 from
`bindings-v0.26.0`, pinned to `5693a0f899bf77f02e59c567e88c8ac22302555a`. The crate uses
`no_std` with `alloc`; its sole runtime dependency is Alloy primitives. The
reference compiler and prover are development dependencies.

The first 576 bytes encode a 23-coordinate deferred point and its claimed
value as 24 field elements of 24 bytes each. The rest is the VM proof.
Supply the XMSS and SPHINCS claims separately as strictly sorted, distinct
pairs of a 40-byte public key and a 40-byte message, plus an optional
32-byte DA root. Keep historical proofs with their original verifier and program.

`Verifier::new` accepts only the pinned program's 8,388,608 stacked words and
checks its fingerprint before preparing evaluation tables. Reuse that context.
`AggregateProof::from_bytes` only decodes the deferred prefix; call
`Verifier::verify` to authenticate the complete proof against expected claims.
Each list digest hashes the concatenated claims in root, public parameter
and message order. The public statement binds the program fingerprint,
both list digests, the DA digest and the deferred claim. The verifier checks
the deferred value only after the VM proof passes.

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

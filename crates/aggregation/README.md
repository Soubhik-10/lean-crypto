# lean-aggregation

leanSPHINCS aggregation using leanVM's `bindings-v0.23.0-beta.3` backend at
`c61a17c4349fc810cb3715cf6d7ae71a871da365`. Claims use 36-byte public keys and
messages. Admission accepts only beta.3 signatures (5,646 bytes). Standalone
160-v1 signatures require a different protocol.

`Claims` sorts and deduplicates `(PublicKey, Message)` pairs in reference order.
It supports `no_std` with `alloc`. The default `std` feature enables the reference
prover and verifier. `experimental-prover` selects the reference experimental
prover. The compatibility feature `asm-keccak` forwards to Alloy. Signature
admission and proving always use the pinned backend.

```rust
use lean_aggregation::{Claims, Message, PublicKey};

let key = PublicKey::repeat_byte(1);
let message = Message::repeat_byte(2);
let claims = Claims::new([(key, message), (key, message)]);
assert_eq!(claims.len(), 1);
```

Call `setup` once before proving. `Aggregator::add_signature` checks the native
signature before retaining its unchanged bytes. `add_child` consumes a verified
child aggregate. `prove` either preserves all input claims or proves a supplied
covered subset. Children move their buffers rather than cloning them.

Received proof bytes do not contain trusted claims: reconstruct expected claims
independently and use `Aggregate::from_bytes`. The reference backend checks the
complete proof, including the deferred bytecode claim. Bound untrusted proof
lengths and signature counts before admission. Proving is blocking and uses
substantial memory.

This adapter covers leanSPHINCS claims; its XMSS list is empty and its DA
commitment absent. It performs no transaction hashing or signing-domain mapping.

```sh
cargo test -p lean-aggregation --release
cargo test -p lean-aggregation --release --no-default-features
```

## Benchmark scope

The [prover benchmarks](../../benchmarks/archive/PROVING_RESULTS.md) use older
revisions. The [beta.3 report](../../benchmarks/README.md) covers standalone signatures.

# lean-aggregation

leanSPHINCS 160-v1 aggregation uses leanVM `bindings-v0.26.0` at
`5693a0f899bf77f02e59c567e88c8ac22302555a` (protocol 13). The adapter
accepts the standalone signer's 40-byte public keys, exact 40-byte messages
and 6,772-byte signatures. Store the protocol version alongside the proof
and claims. Archived beta.3 proofs need their original verifier and claims.

`Claims` sorts and deduplicates `(PublicKey, Message)` pairs in reference order.
It supports `no_std` with `alloc`. The default `std` feature enables the reference
prover and verifier. The previous `experimental-prover` feature remains an
alias for `std`. The `asm-keccak` feature enables the assembly backend for
native signature admission.

```rust
use lean_aggregation::{Claims, Message, PublicKey};

let key = PublicKey::repeat_byte(1);
let message = Message::repeat_byte(2);
let claims = Claims::new([(key, message), (key, message)]);
assert_eq!(claims.len(), 1);
```

Call `setup` once before proving or verifying. `Aggregator::add_signature`
checks the native signature before retaining its unchanged bytes. `add_child`
moves a verified child's buffers into the aggregator. `prove` either preserves
all input claims or proves a supplied covered subset.

Reconstruct expected claims independently and use `Aggregate::from_bytes`.
The reference backend checks the complete proof, including the deferred
bytecode claim. Bound untrusted proof lengths and signature counts before
admission. Proving is blocking and uses substantial memory.

The backend limits each node to a weight of 200,000. Each child contributes
8,200 plus one per child claim. Each fresh signature contributes 100. The
weight limit can be reached before `MAX_RECURSIONS`.

This adapter covers leanSPHINCS claims. Its XMSS list is empty and its DA
commitment absent. It performs no transaction hashing or signing-domain mapping.

```sh
cargo test -p lean-aggregation --release
cargo test -p lean-aggregation --release --no-default-features
```

## Benchmark scope

The [prover benchmarks](../../benchmarks/archive/PROVING_RESULTS.md) use older
revisions. The [benchmark reports](../../benchmarks/README.md) identify the
protocol measured in each run.

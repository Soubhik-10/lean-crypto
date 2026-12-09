# lean-sphincs

A native Rust implementation of the experimental
leanSPHINCS configuration specified by
[EthLib at `03547dd83f298a63e6dcceff0a0b75f6142490aa`](https://github.com/ethereum/EthLib/tree/03547dd83f298a63e6dcceff0a0b75f6142490aa/EthLib/Cryptography/Sphincs).

The default API supports key generation, deterministic signing, reusable signing
keys and verification in `no_std` environments without heap allocation. The
optional `parallel` feature adds internal multithreading with a reusable Rayon
pool and requires `std`. `asm-keccak` enables assembly-accelerated Keccak hashing.

The [beginner guide](../../docs/guide.md) explains the scheme, implementation and benchmarks.

```rust
use lean_sphincs::{B256, SignError, key_gen, sign, verify};

fn round_trip(secret_seed: &B256, message: &B256) -> Result<(), SignError> {
    let public_key = key_gen(secret_seed);
    let signature = sign(secret_seed, message)?;
    assert!(verify(&public_key, message, signature.as_slice()));
    Ok(())
}
```

Prepare a top tree once when signing several messages with the same seed:

```rust
use lean_sphincs::{B256, SignError, SigningKey};

fn sign_messages(seed: &B256, messages: &[B256]) -> Result<(), SignError> {
    let key = SigningKey::new(seed);
    for message in messages {
        let signature = key.sign(message)?;
        assert!(lean_sphincs::verify(&key.public_key(), message, signature.as_slice()));
    }
    Ok(())
}
```

With `parallel`, create the pool once and reuse it for preparation and signing:

```rust
# #[cfg(feature = "parallel")]
# fn main() -> Result<(), Box<dyn std::error::Error>> {
use lean_sphincs::{B256, SigningKey, ThreadPoolBuilder};

let pool = ThreadPoolBuilder::new().num_threads(4).build()?;
let seed = B256::repeat_byte(7); // Example only; use a uniformly random secret seed.
let key = SigningKey::new_parallel(&seed, &pool);
let signature = key.sign_parallel(&B256::repeat_byte(42), &pool)?;
assert!(lean_sphincs::verify(
    &key.public_key(), &B256::repeat_byte(42), signature.as_slice(),
));
# Ok(())
# }
# #[cfg(not(feature = "parallel"))]
# fn main() {}
```

`key_gen_parallel` and `sign_parallel` provide the corresponding one-shot APIs.
Parallelism is inside each operation: tree leaves, independent FORS and lower
trees, and ordered counter-search chunks run across the supplied pool. Every
mode produces the same deterministic signature bytes and errors. The cached key
borrows its seed and retains public tree nodes; it stores no additional owned
secret seed or derived secret. It can be shared by callers while the seed lives.

The caller supplies a secret seed containing 32 uniformly random bytes and keeps
it secret. Messages are exact 32-byte digests; the caller computes the transaction
hash and signing domain. A seed must sign at most `2^30` messages, including
attestations. The library does not generate randomness or track that budget.

## Configuration

| Item | Value |
| --- | --- |
| Public key | 32 bytes: `PK.seed` followed by `PK.root` |
| Message | 32-byte digest |
| Signature | 7,740 bytes |
| Hash | Ethereum Keccak-256, truncated to 16 bytes for tree values |
| FORS | 24 trees, each height 10 |
| WOTS+C | 64 base-4 digits, target sum 128 |
| Hypertree heights | 8, 8, 10, bottom first |
| Valid verification | 515 Keccak-f[1600] permutations |

This is not a verifier for the standard FIPS 205 SHA2/SHAKE parameter sets.
Older leanSPHINCS layouts using `root || public parameter` are incompatible.

## Implementation and provenance

The implementation reads fixed-size signature fields in place. FORS roots and
WOTS chain ends are streamed into Alloy hashers instead of collecting temporary
arrays. Small addressed hashes reuse a contiguous stack buffer. On
x86-64, verification batches independent FORS openings using two SSE2 lanes.
AVX2 builds use four lanes for FORS and batch active WOTS+C chains within a
small window. Both paths use safe SIMD types and stream results in signature
order. Other targets use the selected Alloy backend.

Signing builds each tree once. A roughly 32 KiB stack cache retains the public
nodes of the top tree so its root and selected authentication path share the
same computation. `SigningKey` retains that cache across signing calls. Sequential
key generation uses a streaming tree builder with a small stack instead of
retaining the full tree. Optional parallel preparation fills indexed leaves and
combines them in canonical order; search windows retain the smallest admissible
counter regardless of worker completion order.

Conformance fixtures are derived from EthLib's CC0-1.0 test data, with source
revision and raw-file hashes retained in [tests/vectors](tests/vectors/README.md).
The scheme and this package remain experimental. The older upstream security,
Lean-model and conformance checks are separate from the
[production source-verification guide](../../formal/README.md#production-sphincs-source-verification).
The completed five-configuration source functional-refinement and signing-roundtrip
audit is documented with its certified revision and trust boundary in the
[verification guide](../../formal/docs/verification.md). No independent security
review or audit is claimed.

## Validation

Run the commands below from the workspace root.

```sh
cargo test -p lean-sphincs --release
cargo test -p lean-sphincs --release --features asm-keccak
cargo test -p lean-sphincs --release --all-features
cargo check -p lean-sphincs --lib --no-default-features
cargo clippy -p lean-sphincs --all-targets --all-features -- -D warnings
cargo doc -p lean-sphincs --no-deps --all-features
RUSTFLAGS='-C target-cpu=native' cargo bench -p lean-sphincs --bench signing --features parallel,asm-keccak -- 16
```

Tests cover all 35 pinned key-generation, signing and verification vectors,
byte-for-byte deterministic signatures, round trips, counter-exhaustion errors,
every-byte mutation checks, malformed encodings, and zero allocations across
the sequential APIs, cached-key reuse, and byte equality across one-, two- and
four-worker pools. The benchmark measures serial, cached and internal-parallel
latency on the same fixed inputs and checks their output equality. The
[differential test runner](../../testing/README.md) and
[coverage-guided fuzzers](../../fuzz/README.md) compare this crate with leanVM.

## Formal verification

Formal verification checks mathematical claims about all inputs, rather than
sampling executions. This crate's source contracts relate Charon/Aeneas
translations of the actual Rust bodies to the pinned EthLib specification and a
bounded signer composed from its signing primitives.

The completed five-configuration audit covers public `key_gen`, `sign` and
`verify`, the private signing helper for every `u64` attempt limit, exact signature
serialization, malformed-input rejection, SIMD/scalar tails, observable error
methods and successful signing-to-verification roundtrips. Public `sign` retains
its `2^32` attempt limit and may return `CounterExhausted`; success for every
seed/message is not assumed.

Cached APIs and the pure planning, tree, search and serialization kernels used
by `parallel` have source contracts. The parallel composition theorem assumes
the indexed executor and its argument routing satisfy the documented adapter
contract. The five source configurations do not extract `parallel.rs` or prove
Rayon's runtime and unsafe internals; consult the verification guide for this
separate boundary.

[What “fully verified” means, examples, the certified revision, model assumptions,
and reproduction](../../formal/docs/verification.md) explains this functional
claim. The [source-verification workflow](../../.github/workflows/sphincs-source.yml)
checks all five production configurations. The proofs trust the pinned
translation and explicit standard-library/Alloy/`wide` models; cryptographic
hardness, constant time and compiled-code correctness are outside their scope.

The older [formal workflow](../../.github/workflows/formal.yml) uses the Lean 4 specification
and security proofs from [leanEthereum/leanVM](https://github.com/leanEthereum/leanVM/tree/f95bc21a4875e10a733f4b2e56f1d4adb81536eb/formal),
pinned to `f95bc21a4875e10a733f4b2e56f1d4adb81536eb` in
[formal/upstream.json](../../formal/upstream.json). leanVM credits
[Verified-zkEVM/leanerVM](https://github.com/Verified-zkEVM/leanerVM) as the source
of its vendored formalization. The SPHINCS specification is
[`Statement/LeanSphincs.lean`](https://github.com/leanEthereum/leanVM/blob/f95bc21a4875e10a733f4b2e56f1d4adb81536eb/formal/Statement/LeanSphincs.lean);
its security proof is in
[`formal/lean_sphincs`](https://github.com/leanEthereum/leanVM/tree/f95bc21a4875e10a733f4b2e56f1d4adb81536eb/formal/lean_sphincs).

On pull requests and pushes to `main`, CI rebuilds those proofs with the Lean
kernel enabled, rejects proof escapes, and checks that the end theorems use only
`propext`, `Classical.choice` and `Quot.sound`, as upstream CI does. The security
theorem concerns strong unforgeability of the modeled scheme in the
random-permutation model, under its stated assumptions and query bounds.

CI also compares this crate directly with the executable Lean model. It exports
key generation, deterministic signatures and verification results from this
Rust checkout, then requires the model to agree on every case. The corpus
includes all 35 pinned vectors, reproducible generated seeds/messages, signature,
key and message mutations, and malformed lengths. Comparisons run separately
for SSE2/AVX2 and RustCrypto/`asm-keccak`. CI saves the corpus, seed, results,
upstream revision and axiom report for replay. Missing cases fail the job.

The repository also kernel-checks [additional Lean equivalences](../../formal/Implementation/Algorithms.lean)
for the verifier's index loop, WOTS recovery schedule and bounded least-counter
search, including signing failure at the actual 32-bit counter limit. These are
relationships between Lean algorithm descriptions; they do not prove the compiled
Rust program correct. Component tests compare real production functions with the
same pinned Lean specification and check counter/codeword/tree boundaries and
AVX2 scalar tails. Both real Lean executables must reject deliberately wrong
expected results in every matrix job.

That older evidence has three levels: security theorems about the Lean specification,
proved relationships between Lean descriptions, and finite Rust-to-Lean
conformance tests. Those Lean equivalences do not transfer oracle-query
security bounds to Rust's different hash-call order. Rust/backend semantics,
compilers and test parsers remain trusted; constant time and side channels are
outside these proofs. [Proof inventory, limits and reproduction](../../formal/README.md).

The [Rust workflow](../../.github/workflows/rust.yml) additionally checks formatting,
strict library Clippy, documentation, unused dependencies, the declared Rust 1.90
minimum, `no_std` ARM Cortex-M compilation, SSE2/AVX2/ARM64 tests and macOS/Windows
compilation. Existing CodSpeed benchmarks, differential tests and fuzzing remain
separate checks.

## Benchmarks

Measured 23 November 2026 on an AMD Ryzen 9 8940HX, Linux/WSL2 x86_64,
Rust 1.97.1, native CPU flags, `asm-keccak`, thin LTO, one codegen unit,
and logical CPU 8:

| Native API | lean-sphincs | Unmodified pinned leanVM | Speedup |
| --- | ---: | ---: | ---: |
| Verification | 38.56 µs | 128.86 µs | 3.34x |
| Signing | 93.23 ms | 127.25 ms | 1.36x |
| Key generation | 48.68 ms | 66.28 ms | 1.36x |

Three fresh processes retain 132 samples per operation over 11 shared fixtures.
Public keys and complete deterministic signatures must match before timing.
Both libraries use native optimizations; the reference uses its CPU-selected
Keccak kernel. This crate verifies encoded signature bytes, while the reference
receives already parsed inputs. No samples are removed. These are native API
measurements; setup and correctness checks are untimed.

```sh
bash benchmarks/compare.sh native --cpu 8 --cc clang --session benchmarks/results/signatures
```

Requires Linux/WSL and the [listed tools](../../benchmarks/SUITE.md#requirements).
[Raw samples and setup](../../benchmarks/data/native-2026-11-23.json),
[sampling commands](../../benchmarks/SUITE.md#compare-ours-leanvm-and-ecrecover),
and [batching explanation](../../benchmarks/BATCHING.md). Frequency, temperature
and the SMT sibling are not controlled; results are specific to this host.

## License

MIT OR Apache-2.0 for this implementation. EthLib-derived test data is CC0-1.0.

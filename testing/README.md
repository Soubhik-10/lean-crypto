# Randomized differential testing

This isolated test package compares this crate with the Rust leanSPHINCS
implementation in leanVM at `5693a0f899bf77f02e59c567e88c8ac22302555a`.
The Git revision and lockfile are fixed; no neighboring checkout is required.
The production library gains no reference, RNG or JSON dependency.

Every generated case checks public-key equality, all 6,772 signature bytes,
and verification of both implementations' signatures by both verifiers.
One case in 64 repeats both signers to check determinism. Each case also checks
mutations of the randomizer, FORS secret and path, every layer's counter, chain
values and authentication path, public key, message, key-half order, truncations
and trailing bytes. Both verifiers must agree and reject these single mutations.

Run 10,000 independent random seed/message pairs:

    cargo +1.97.1 run --release --locked --manifest-path testing/Cargo.toml --bin differential -- --cases 10000 --jobs 8

Use `--features asm-keccak` or `--features tiny-keccak` before `--bin` to select
another hashing implementation. `RUSTFLAGS` selects CPU compilation flags.
For the affected CPU-tuned tiny-keccak configuration, include
`-C no-vectorize-slp` through the final Thin LTO build.

An omitted master seed comes from the operating system and is printed and saved.
Each case uses a separate ChaCha20 stream identified by its index. Results are
independent of thread scheduling. `--seed` accepts exactly 32 hexadecimal bytes;
`--start` selects a range for sharding or replay. These seeds are test inputs.

Summaries and counterexamples are saved under ignored `testing/results`.
A failure records the master seed, index, actual input, stage and mismatched
bytes. A 160-v1 `.sign` file holds the 32-byte seed and 40-byte message. The
`.wire` file for a verification mismatch starts with a 40-byte key and 40-byte
message followed by the exact signature bytes. Replay historical 144-bit
artifacts with the recorded revision. To replay a 160-v1 case, use its index.

    cargo +1.97.1 run --release --locked --manifest-path testing/Cargo.toml --bin differential -- --seed MASTER_SEED --start CASE_INDEX --cases 1 --jobs 1 --out testing/results/replay

A run passes only when every requested case completes. A panic or mismatch stops
new work and returns a failing exit status. Build metadata records compiler,
flags, reference revision and a digest of source bytes embedded at compilation.
The run also records Git status, elapsed time and actual comparison counts.

The security workflow configures 256 cases per push/PR and 10,000 per nightly
job, covering the three hash backends, baseline/CPU-tuned x86-64, and ARM64.
Manual workflow dispatch accepts a larger campaign size. Tests supplement
independent security review; passing them does not establish an audit.

## Hash cache regression

The isolated cache test enables Alloy's process-global Keccak cache and checks
that it is active with a public probe. It then verifies that key generation,
signing and verification produce no cache accesses, preventing secret hash
preimages from being retained when an application enables the cache.

```sh
cargo +1.97.1 test --release --locked --manifest-path testing/Cargo.toml --test cache_regression --features cache-regression
```

The security workflow runs this test on every relevant push and pull request.
The cache features are confined to this test package.

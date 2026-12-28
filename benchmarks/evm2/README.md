# Signature comparison harness

The leanSPHINCS and Keccak references both use leanVM
[`bindings-v0.26.0`](https://github.com/leanEthereum/leanVM/tree/5693a0f899bf77f02e59c567e88c8ac22302555a).
The 160-v1 profile uses 40-byte public keys/messages and 6,772-byte signatures.
Setup checks exact public-key and deterministic-signature agreement before
timing. The [fixtures](../../crates/sphincs/tests/vectors/v160/README.md)
retain their [v0.25.0 provenance](https://github.com/leanEthereum/leanVM/tree/9e2be15fa108cebd2b374f20e7e5955af6cacdbf).

## Full standalone suite

Run from the repository root:

```sh
bash benchmarks/compare.sh sphincs-full plan --passes 2
bash benchmarks/compare.sh sphincs-full build --passes 2
bash benchmarks/compare.sh sphincs-full --passes 2 \
  --session benchmarks/results/sphincs-160-v1-full
```

Planning and building start no measurements. The final command builds, runs
and reports SSE2/AVX2 with RustCrypto/assembly hashing. Each configuration has
93 cases, 44 samples per case in each of two fresh processes, 100 ms warmup
and a 20 ms adaptive batch target. Add `--resume` with the same options and
session path to validate and continue an interrupted run.

| Group | Cases per configuration | Boundary |
| --- | ---: | --- |
| `direct` | 6 | Native key generation, signing and verification for both libraries |
| `macro` | 29 | Wire APIs and parsed-reference verification over the mixed corpus and three individual fixtures, plus evm2 recovery |
| `reject` | 16 | Eight invalid-input paths for both libraries |
| `hash` | 42 | Fourteen lengths through Alloy, reference single-state and reference batched Keccak |

The mixed corpus has 11 shared inputs: three pinned fixtures and eight
deterministic generated cases. `--per-fixture` adds separate rows for the
three pinned fixtures. The shorter `sphincs` preset selects mixed wire APIs
and rejection cases only. Presets default to three passes unless overridden.

Our verifier borrows encoded signature bytes. Reference wire verification
includes decoding; its direct and `verify_parsed` controls receive parsed
inputs. Direct signing/key generation return native values; wire cases include
the harness's serialization. Every signing/key-generation call recomputes from
the seed. Fixture setup, comparisons and provider initialization are untimed.

The hashing selection changes Alloy, including evm2 address hashing. leanVM
keeps its own CPU-selected backend. Isolated Keccak lengths are
`0, 32, 58, 62, 72, 76, 128, 132, 135, 136, 137, 328, 688, 4096` bytes.
The 72-byte row is a generic Keccak control, not a SHAKE256 benchmark.
Reference batched-hash timings are normalized per input and measure throughput.

evm2 is pinned to `e681662b6d9ec59edafd112f7c8d64f49f1e6dd1`.
The lockfile selects `alloy-primitives` 1.7.3 from crates.io. Recovery calls the actual
provider, including compact signature parsing, recovery, serialization and
address hashing. It excludes EVM dispatch and transaction gas. The harness's
manifest and lockfile are isolated from the library workspace.

## Results and replay

The [historical beta.3 report](../README.md) covers all four configurations
and 32,736 retained sample batches for the 144-bit profile. It records source
and binary hashes, flags, resolved Cargo features, iteration counts and
timing denominators. All outliers are retained. Percentiles describe batch
averages.

```sh
bash benchmarks/run.sh report \
  --measurements benchmarks/data/sphincs-beta3-full-1619000-2026-12-10.json
```

Reporting starts no benchmark. See the [suite guide](../SUITE.md) for tool
requirements, CPU/compiler selection, fingerprints, timeout and resume.
Aggregation, aggregate verification and proving were not measured in this run.

## CodSpeed

```sh
cargo bench --manifest-path benchmarks/evm2/Cargo.toml --bench codspeed --features v160
cargo bench --manifest-path benchmarks/evm2/Cargo.toml --bench codspeed --features v160,asm-keccak
```

The `v160_*` cases check leanSPHINCS 160-v1 against leanVM bindings v0.26.0
and the pinned 40-byte message and public key vector. `v160_sign` rebuilds
the key from its seed. `v160_sign_cached` prepares the signing key before
measurement. Both use the same three inputs. CI tracks simulated results for
SSE2 and AVX2 with RustCrypto and assembly hashing separately. The recovery
and Keccak controls keep their existing names.

The `fast_keccak` series enables `v160,asm-keccak,fast-keccak`. Its
`v160_keccak_x4` cases check four distinct messages against Alloy before timing
portable and runtime-dispatched batches of 62, 66, 82, 112 and 120 bytes.
Each result covers a whole four-message batch.

### Same-runner comparisons

PR job summaries include native timings for the base and candidate on one
logical CPU. Both use the same toolchain and flags. The harness runs base,
candidate, candidate, base and averages each pair of medians. Negative time
changes indicate less time per operation. These timings supplement CodSpeed
simulation when historical results come from different machines.

On `main` the fast Keccak job compares dispatch off and on at the same commit.
Check the CPU features in the summary before interpreting the fallback.
To repeat this comparison locally on Linux with Bash, jq and taskset, run

```sh
cd benchmarks/evm2
BENCH_PACKAGE=lean-sphincs-evm2-bench BASE_FEATURES=v160,asm-keccak \
  FEATURES=v160,asm-keccak,fast-keccak bash paired.sh .
```

### Signature benchmarks

The benchmark name identifies the scheme and what key material is timed.

| Example label | Timed work |
| --- | --- |
| `ml_dsa_44_keypair_from_seed` | Expand a fixed 32-byte seed into the signing key and prepared public key |
| `slh_dsa_shake_128s_keypair_from_rng` | Draw seeds and construct the signing and public keys |
| `p384_keypair_from_rng[Native]` | Sample a private scalar and derive its public point |
| `lean_sphincs_v160_public_key_from_seed` | Derive the public key from a fixed secret seed |

The RNG cases draw from ChaCha20 inside the timed loop. RNG initialization
is excluded. The `codspeed_dsa` target also measures deterministic signing
and verification for ML-DSA-44/65 and SLH-DSA-SHAKE-128s/256s/256f. It uses
a fixed 32-byte message, an empty context and a prepared verification key.
The original `_sign` case returns an owned signature. `_sign_into` reuses
caller storage. SLH-DSA also measures `_prepare_top_tree`, `_sign_cached`
and `_sign_cached_into`. Storage allocation is outside every timed loop.
Only the preparation case times construction of the cache. Each alternative
signer must match the owned bytes and pass public verification before timing.
CI runs this suite once on the x86-64 baseline.

The [main run at `bc51cd4`](https://github.com/Soubhik-10/lean-crypto/actions/runs/51798537964/job/160136284853)
reported 29 distinct DSA `Measured:` rows. It preserved all 15 identifiers
from the [main run at `41533bc`](https://github.com/Soubhik-10/lean-crypto/actions/runs/51767348904/job/160036422279)
and added five `_sign_into` rows plus three each for `_prepare_top_tree`,
`_sign_cached` and `_sign_cached_into`. Both validation steps passed.

| Main revision | DSA rows | Simulation and upload | Whole benchmark job |
| --- | ---: | ---: | ---: |
| `41533bc` | 15 | 4 min 23 s | 6 min 12 s |
| `bc51cd4` | 29 | 11 min 37 s | 13 min 6 s |

The hosted job took 6 min 54 s longer. The simulation and upload step
grew by 7 min 14 s. Both jobs ran only the DSA suite. The workflow and
signer changed between runs, so these elapsed times cannot isolate the
cost of the new rows. For native timings and stack observations see
[the separate signing probes](dsa/SIGNING_STACK.md).

```sh
cd benchmarks/evm2
cargo codspeed build --locked --measurement-mode simulation -p lean-dsa-bench --bench codspeed_dsa
cargo codspeed run -p lean-dsa-bench
```

The `codspeed_ecdsa` target compares native P-384 and P-521 against RustCrypto
for key generation, signing, verification and compressed SEC1 key parsing.
Both verifiers parse the same uncompressed public key and raw signature.
CI selects the curve suite independently of ML-DSA and SLH-DSA.

```sh
cd benchmarks/evm2
cargo codspeed build --locked --measurement-mode simulation -p lean-ecdsa-bench --bench codspeed_ecdsa
cargo codspeed run -p lean-ecdsa-bench
```

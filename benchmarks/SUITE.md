# Linux benchmark suite

The benchmark kernels are Rust. Bash orchestrates planning, compilation, CPU
allocation and execution; `jq` validates JSON; `awk` computes statistics.
Run the suite on Linux.

## Requirements

Use Bash 4.3 or newer, jq 1.6 or newer, awk, Git, GNU coreutils, util-linux
(`taskset`, `flock`, `setsid`) and the Rust 1.97.1 toolchain. Assembly builds also
need a working C toolchain, Perl and patch. Install build tools through the Linux
distribution's package manager; install Rust with rustup.

Run commands from the repository root. Paths containing spaces are supported.
The scripts do not change power settings or CPU frequency policy.

## All signature profiles and hashes

Both commands build the same native and reference implementations into one
binary per configuration. They check fixtures without starting the sampler.
The AWS-LC reference requires a C toolchain.

```sh
bash benchmarks/compare.sh signatures check
bash benchmarks/compare.sh signatures check --features shared-shake,fast-keccak
```

| Workload | Reference | Comparison |
| --- | --- | --- |
| leanSPHINCS 160-v1 | leanVM bindings v0.26.0 | Public key derivation, one-shot signing from a seed, wire verification |
| ML-DSA-44 and 65 | RustCrypto ml-dsa 0.1.3 | Seed expansion, deterministic signing, wire verification |
| ML-DSA-44 and 65 | aws-lc-rs 1.19.0 | Seed expansion, randomized signing into a caller buffer, wire verification |
| ML-DSA-65 `verify-tempo-32` | AWS-LC and RustCrypto | Pure ML-DSA verification over precomputed 32-byte digests with an empty context |
| SLH-DSA-SHAKE-128s, 256s and 256f | RustCrypto slh-dsa 0.2.0 | Random key generation, deterministic signing, wire verification |
| P-384 and P-521 | RustCrypto p384 0.14.0 and p521 0.14.1 | Random key generation, randomized signing, uncompressed SEC1 and raw signature verification |
| Keccak-256 | Uncached Alloy | 11 scalar lengths from 0 to 4,096 bytes and five four-message batches on x86-64 with SSE2 |
| SHAKE128 and SHAKE256 | RustCrypto shake 0.1.0 | Six split-update and split-read cases per rate, including rate boundaries |

Signature batches use five distinct 40-byte messages and empty DSA contexts, except
for `verify-tempo-32`, which uses their Keccak-256 digests. The AWS-LC path
in that case includes Tempo's length checks and SPKI wrapping on each call.
Digest generation and transaction processing are outside the comparison.

All verifiers must accept the fixtures and reject changed messages. Matched
seeds and randomness must produce identical keys and signatures. ECDSA
uses each library's key generator and cross-imports the scalars before signing.
ChaCha20 initialization is outside the timed operations. The seeds are public
benchmark fixtures.

ML-DSA `sign-randomized-into` includes each signer's randomness source
(native ChaCha20 and AWS-LC's internal generator) and reuses output buffers.
The harness cross-verifies these signatures in both directions. Deterministic
`sign` remains a separate RustCrypto comparison. Key generation and verification
share one native measurement across references.

The standalone hash comparisons always include the in-house implementations.
`shared-shake` selects the shared scalar SHAKE paths for the post-quantum
schemes. `fast-keccak` enables leanSPHINCS short-batch dispatch. These options
can be selected independently. Neither replaces every hash in a signature.

`signatures run` times a single configuration on one logical CPU and writes
JSON to stdout. Each pair reports
the two medians in ns/op and the reference median divided by the native median.
Values above 1 mean the native implementation took less time. The report
retains all 21 randomized rounds for a single run. Four-message Keccak rows
report throughput per message.

### Signature benchmark matrix

Use a new session directory for each comparison. The first command starts
timing. The second reprints the table from the saved reports.

```sh
bash benchmarks/compare.sh signatures matrix --session benchmarks/results/signatures
bash benchmarks/compare.sh signatures report benchmarks/results/signatures
```

The matrix runs the full suite for every combination of the two hash features.

| Build | `fast-keccak` | `shared-shake` |
| --- | --- | --- |
| Default | Off | Off |
| Fast Keccak only | On | Off |
| In-house SHAKE only | Off | On |
| Both | On | On |

Each build uses the same CPU, compiler flags and corpus within a pass.
The runner starts a fresh process for every build and pass, rotating the order
so each build occupies each position once. All four builds run the P-curve
cases as controls since both curves keep the same SHA-2 paths.
With one CPU, the four passes run sequentially. Supply four logical CPU IDs
on separate physical cores, e.g. `--cpu 6,12,22,28`, to run passes concurrently.
Each pass stays on its assigned CPU and writes its own log. Compare builds
within each pass because concurrent runs share power and memory bandwidth.
Each of four passes uses five new deterministic seed/message pairs and seven
randomized rounds. That gives 20 distinct pairs and 28 rounds per build.
Known-answer and zero-input checks run separately before timing.

The first table compares default and both features. The second compares
the two single-feature builds. Each row shows the median of four pass
medians followed by their minimum and maximum in brackets. These ranges
describe variation across passes and do not estimate confidence levels.
The 16 JSON files retain individual samples, randomized signing, the
32-byte digest case, reference timings and standalone hashes. Compare
each single-feature build with the default in the same pass before
attributing a change to that feature.

For a single default run and a single feature-enabled run, use
`bash benchmarks/compare.sh signatures report default.json shared-fast.json`.
The report also accepts the [archived compressed JSON files](SIGNATURES.md#reproduction).

## Compare ours, leanVM and ecrecover

The standalone comparison uses 160-v1 and the Keccak reference from leanVM
`bindings-v0.26.0` at `5693a0f899bf77f02e59c567e88c8ac22302555a`.
Use a new session for this revision.

```sh
bash benchmarks/compare.sh sphincs-full plan --passes 2
bash benchmarks/compare.sh sphincs-full build --passes 2
bash benchmarks/compare.sh sphincs-full --passes 2 --session benchmarks/results/sphincs-160-v1-full
```

This selects SSE2 and AVX2 with RustCrypto and assembly hashing, 11 shared
fixtures, two processes per configuration and 44 samples per case per process.
It uses 100 ms warmup and a 20 ms adaptive batch target. Each configuration has
93 cases: six direct APIs, 29 wire/parsed API and recovery cases, 16 rejection
cases and 42 hash cases. Wire APIs cover the mixed corpus and three individual
fixtures. It starts no aggregation or proof workload. The shorter `sphincs`
preset selects mixed wire APIs and rejection cases only. Presets default to
three passes unless overridden. The [historical beta.3 results](README.md)
retain all 32,736 sample batches for the 144-bit profile.

Run these from the existing repository. The focused entrypoint builds, measures
and reports automatically. Published historical measurements retain their
original setup and are kept separate from the current campaign.

```sh
# Inspect jobs without building or measuring.
bash benchmarks/compare.sh native plan

# Our key generation/signing/verification, stock leanVM APIs and real evm2 recovery.
bash benchmarks/compare.sh native --session benchmarks/results/native-comparison

# Add RustCrypto/assembly hashing and C-backed/k256 recovery controls.
bash benchmarks/compare.sh backends --session benchmarks/results/backend-comparison

# Isolate the hashing kernels; no signature/proof timings in the results.
bash benchmarks/compare.sh hashes --session benchmarks/results/hash-comparison
```

The native/backends presets use 11 shared PQ fixtures, 44 batch samples per
process, three fresh processes per configuration, 300 ms warmup and 20 ms batch
targets. Kernels are interleaved in randomized order. The hashes preset uses
30 samples and 500 ms warmup. Setup validates the fixtures before timing.
The `direct` group calls unmodified native APIs; the local experimental
batching adapter is excluded. Each k256 job measures recovery only; matching
PQ measurements are supplied by the same-hashing C-provider configuration.

The runner chooses the first allowed logical CPU unless `--cpu` is supplied.
Set `--cc` to an installed C compiler executable to make compiler comparisons
explicit. Each preset/compiler gets a separate build directory; source and
binary fingerprints guard runs and resume.

```sh
# Select CPU 8 only if it is in this process's allowed allocation.
bash benchmarks/compare.sh native --cpu 8 --cc clang \
  --session benchmarks/results/native-clang

# Override the workload length; direct sample counts must be multiples of 11.
bash benchmarks/compare.sh native --samples 88 --passes 3 --sample-ms 50 \
  --session benchmarks/results/native-long

# Build without starting measurements.
bash benchmarks/compare.sh native build --cc clang

# Resume skips rebuilding and validates the existing session/binaries.
bash benchmarks/compare.sh native --session benchmarks/results/native-comparison --resume

# Regenerate reports without executing any benchmark.
bash benchmarks/compare.sh native report --session benchmarks/results/native-comparison
```

Keep the same preset, compiler and workload overrides when resuming. A fresh
run requires a new session path. Output includes `README-benchmarks.md`,
`summary.json`, `summary.csv`, normalized `measurements.json`, complete raw
reports and setup fingerprints. No result is written into the repository README.

## Aggregate verifier

This preset was not run in the 10 December 2026 campaign. Published aggregate
verification, aggregation and proving results remain explicitly historical,
with their original revisions and formats.

The verifier preset uses the same CPU-allocation, process-launch and machine/source
fingerprint helpers. It compares the independent `lean-verifier` with its pinned
native leanVM verifier on the same leaf and recursive aggregate proofs, including
deferred evaluation, both with and without decoding. All setup and proving are
outside the timer. Default and assembly streaming hashes are separate builds.

```sh
bash benchmarks/compare.sh verifier plan
bash benchmarks/compare.sh verifier build
bash benchmarks/compare.sh verifier --cpu 8 --session benchmarks/results/verifier-run
bash benchmarks/compare.sh verifier report --session benchmarks/results/verifier-run

# Optional longer workload; three fresh processes per hashing build remain the default.
bash benchmarks/compare.sh verifier --cpu 8 --rounds 9 --iterations 60 \
  --session benchmarks/results/verifier-long
```

The default is three fresh processes, five sampling rounds each and 30 calls
per round. Calls alternate implementation order, and hashing-build order rotates
between processes. Reports use medians of per-round means and paired round ratios;
every individual timing is retained. The leaf contains two leanSPHINCS signatures,
and its recursive parent retains one claim; both use log-inverse-rate 1. Verification
alone assumes decoded proofs; decoding + verification includes unpruning and its
hashes. Program preparation and reference proving are excluded from both.

Select `--hashing portable` or `--hashing assembly` for one build. `--target-cpu`
defaults to `native`; CPU selection must lie inside the current allocation.
A new run requires a fresh `--session`. Metadata records the exact source and
binary fingerprints, dependency features, Rust/C compiler, flags, CPU and sampling
settings. The report rejects missing/duplicate processes and incomplete samples.
See the [crate results](../crates/verifier/README.md#validation-and-benchmarks).

## Native signature and evm2 matrix

Planning probes CPU/OS instruction support without generating keys, signatures
or proofs. Unsupported ISA targets are listed in `skipped`. On ARM, select
`native`; x86-specific targets are skipped. Choose a logical CPU inside the
current process allocation with `--cpu`; the default is the first allowed CPU.

```sh
bash benchmarks/run.sh plan --profile raw --groups direct,ecrecover
bash benchmarks/run.sh build --profile raw --groups direct,ecrecover
bash benchmarks/run.sh run --profile raw --groups direct,ecrecover
```

`build` only compiles and inspects `--describe`. Only `run` starts measurements.
The Rust binary checks shared fixtures before sampling. Both libraries' public
keys and complete deterministic signatures must agree before timing.

The matrix covers five x86 compiler targets, three Alloy hashing backends and
two evm2 ECDSA recovery providers. The alternative k256 provider gets a
recovery-only job, since changing the recovery provider does not change the
signature algorithms. `raw` is the default profile and excludes local adapters.

| Selection | Choices |
| --- | --- |
| `--targets` | `baseline`, `v2`, `v3`, `v4`, `native` |
| `--hashing` | `portable` (RustCrypto), `tiny` (tiny-keccak), `assembly` (asm-keccak) |
| `--recovery` | `libsecp256k1`, `k256` |
| `--groups` | `direct`, `ecrecover`, `macro`, `reject`, `hash` |

The target identifiers map to `x86-64`, `x86-64-v2`, `x86-64-v3`, `x86-64-v4`
and `native` compiler flags. README labels use SSE2, SSE4.2, AVX2, AVX-512 and
native. The complete x86 matrix has 30 configurations and 120 operation/build
pairs when selecting `direct,ecrecover`.

| Profile | Samples per pass | Passes | Scope |
| --- | ---: | ---: | --- |
| `raw` | 44 | 3 | Six native API calls over 11 shared inputs |
| `rust` | 40 | 1 | Encoded APIs, rejection and isolated hashing |
| `quick` | 30 | 1 | Encoded APIs over three specification fixtures |
| `publication` | 500 | 3 | Longer encoded-API campaign |
| `comprehensive` | 500 | 3 | Per-fixture APIs, rejection and hashing |
| `hashes` | 500 | 3 | Isolated hashing |
| `comparison` | 44 | 3 | Same-scheme comparison; the full preset selects direct/wire APIs, fixtures, rejection and hashing |

Override `--samples`, `--passes`, `--sample-ms`, `--groups` and
`--cooldown-seconds` explicitly. Direct sample counts must be a multiple
of the shared corpus size. The reported duration is a lower bound; it excludes
fixture generation, calibration and operations longer than the requested batch.

A focused build/run pair is:

```sh
bash benchmarks/run.sh build --profile raw --targets native --hashing portable,assembly --recovery libsecp256k1 --groups direct,ecrecover
bash benchmarks/run.sh run --profile raw --targets native --hashing portable,assembly --recovery libsecp256k1 --groups direct,ecrecover --session benchmarks/results/my-run
```

Builds are stored under ignored `benchmarks/build/linux`.
Each configuration preserves its own executable and hash.
The index records exact Rust flags, compiler, resolved Cargo features, dependency
sources and the C build environment. Source hashes and binary hashes must match
before execution. Process-global Keccak caching is rejected.

## Direct public API comparison

The `direct` kernels in [matrix.rs](crypto/matrix.rs) call this library and upstream
leanVM without a local batching adapter:

```rust
reference_sphincs::key_gen(&seed.0);
reference_sphincs::sign(&seed.0, &message.0);
reference_sphincs::verify(&parsed_key, &message.0, &parsed_signature);
```

Our corresponding calls are `lean_sphincs::key_gen`, `lean_sphincs::sign` and
`lean_sphincs::verify`. Arguments and results pass through `black_box`.
Verification uses parsed native inputs for leanVM and encoded bytes for this
crate. Signing and key generation return native values and recompute from the
seed on each call, without extra timed serialization.

The hash labels select Alloy hashing. leanVM uses its own CPU-selected code;
its signature and Keccak packages have no optional Cargo features. Raw builds
must report `experimental_adapter: false`. The historical `batched` signature experiment
is separate from this matrix. Batched Keccak throughput measurements remain
in the `hash` group.

See [published setup](README.md#setup) for revisions, API boundaries and recovery-provider definitions.

## tiny-keccak compiler workaround

Affected tiny-keccak AVX2, AVX-512 and native builds automatically apply
`-C no-vectorize-slp` through the complete Thin LTO build. This avoids the
reproduced LLVM 22 code-generation regression while retaining explicit SIMD.
The configuration ID ends in `-no-slp`, and the exact flag is recorded.

`--disable-slp` applies the same flag to every selected backend.
`--unmodified-tiny` explicitly disables the automatic workaround for diagnosis.
Flags apply to both Rust libraries within a binary. Dependency-only profile
changes did not fix the original final-binary regression.

## Execution, interruption and resume

`taskset` applies affinity before the benchmark process starts. Native binaries
also wait for an input start gate. `flock` prevents cooperating runners from
measuring on the same CPUs. An interrupted or timed-out command has its process
group terminated, including recursive children. `--timeout SECONDS` optionally
bounds each native binary; the default has no timeout.

The session journal records successful tasks, raw-file hashes and the shared
corpus hash. Each task retains every elapsed time, iteration count, work-item
count, input offset and within-round position. No outliers are removed.
Incomplete files cannot be reported as complete. Resume validates sources,
compiler, binary hashes, machine conditions, completed samples and corpus:

```sh
bash benchmarks/run.sh run --profile raw --targets native --hashing portable,assembly --recovery libsecp256k1 --groups direct,ecrecover --session benchmarks/results/my-run --resume
```

Use the same options as the original session. Completed tasks are not rerun.
Partial attempts are archived within the session before retrying their names.

## Reports

Reporting never compiles or executes a benchmark:

```sh
bash benchmarks/run.sh report --session benchmarks/results/my-run
bash benchmarks/run.sh report --measurements benchmarks/archive/data/raw-api-measurements.json
bash benchmarks/prover/run.sh report --measurements benchmarks/archive/data/proving-measurements.json
```

Generated `summary.json`, `summary.csv` and `README-benchmarks.md` stay under the
ignored results directory. Session reports also export normalized measurements.
The root README and committed measurements are never overwritten automatically.
`--no-reference` omits comparison columns from the native Markdown draft.

Statistics include complete medians, means, standard deviations, p05/p95/p99,
per-pass medians and a 95% circular block-bootstrap interval. Blocks of ten
samples are drawn within each pass; every original sample is retained. The
bootstrap defaults to 2,000 resamples and uses a fixed seed; `--bootstrap`
selects 100 through 100,000 resamples. Bootstrap draws are reproducible with the
same awk implementation. These distributions describe batch averages, not
individual-operation tail latencies or performance across machines.

Published schema versions 1 and 2 are accepted. Missing/duplicate passes,
missing samples, invalid denominators and duplicate operation/build records are
rejected. Percent faster means `(baseline time / compared time - 1) * 100%`,
calculated before formatting; negative values remain visible.

## Stock leanVM proving

[The prover runner](prover/README.md) compares unmodified upstream CLIs using
`--prover stable` and `--prover experimental`. Those are runtime options.
Its quick plan covers both pinned revisions, three workloads, one worker and up
to sixteen available physical cores. It includes leaf and recursive aggregation.
Only `run --execute` generates signatures or proofs, including cache preparation.

## Published measurements

[Current Rust results](README.md) link to the retained datasets and setup.
[Historical reports](archive/README.md) contain older native matrices, local
adapter experiments and upstream proving campaigns. The [data index](data/INDEX.md)
lists current evidence without mixing campaigns.

Historical source hashes, build paths and sampling settings remain unchanged
inside the retained raw files. Current reports do not pool those campaigns.

## Setup validation

```sh
bash benchmarks/suite/test_setup.sh
```

The shell tests use synthetic executable/report fixtures. They cover CPU/ISA
selection, SLP controls, timing denominators, report completeness, bootstrap
statistics, affinity, timeout cleanup, session reporting and no-op resume.
Changed source, binary or sample hashes must be rejected. No cryptographic
benchmarks or upstream proofs are run by this test suite. Linux CI also checks
shell syntax and compiles the CPU probe.

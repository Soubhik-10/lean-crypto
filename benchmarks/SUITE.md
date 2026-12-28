# Linux benchmark suite

See the [benchmark guide](README.md#linux-comparison-suite) for requirements.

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
| leanSPHINCS | leanVM bindings v0.26.0 | Public key derivation, one-shot signing from a seed, wire verification |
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

### Full crypto benchmarks

Select **Actions → Full crypto benchmarks → Run workflow** and choose a ref.
The workflow runs on demand in one Linux x86-64 job. The job summary shows
native times and matched reference speedups. Download the artifact for
the Markdown report, runner details, logs and 64 raw JSON files.

The full matrix runs every signature and hash case above with all 16 on/off
combinations of the following features. Each build runs four passes on the
same host. Enabled features and the selected leanSPHINCS and standalone
Keccak batch backends are recorded separately, so a CPU fallback is visible.

| Feature | Affected operations |
| --- | --- |
| `fast-keccak` | leanSPHINCS short batches, with AVX-512VL when available |
| `asm-keccak` | Alloy single-message Keccak in leanSPHINCS and the standalone Alloy reference |
| `shared-shake` | Scalar SHAKE in leanSPHINCS, ML-DSA and SLH-DSA |
| `native-sha2` | SHA-384 and SHA-512 in P-384 and P-521 |

The workflow also measures standalone SHA-384 and SHA-512, short Keccak
inputs with and without assembly, and cached leanSPHINCS signing for all
eight combinations of its three hash features. Each cached signing run
compares serial execution with pools of 1, 2 and 4 workers. The workflow
runs these per-crate benches after the matrix finishes.

To run the 16 builds locally, use a new session directory. To read an
existing run, point the final command at the extracted `matrix` directory.

```sh
export RUSTFLAGS=-Ctarget-cpu=x86-64
bash benchmarks/compare.sh signatures matrix --all --session benchmarks/results/full/matrix
bash benchmarks/compare.sh signatures report benchmarks/results/full/matrix
```

### Signature benchmark matrix

Use a new session directory for each comparison. The first command starts
timing. The second reprints the table from the saved reports.

```sh
bash benchmarks/compare.sh signatures matrix --session benchmarks/results/signatures
bash benchmarks/compare.sh signatures report benchmarks/results/signatures
```

Without `--all`, the matrix reproduces the original four configurations.

| Build | `fast-keccak` | `shared-shake` |
| --- | --- | --- |
| Default | Off | Off |
| Fast Keccak only | On | Off |
| In-house SHAKE only | Off | On |
| Both | On | On |

Each build uses the same CPU, compiler flags and corpus within a pass.
The runner starts a fresh process for every build and pass, rotating the order
so each build occupies each position once. In the 16-build matrix, every
build visits each quarter of the order once. The original four builds run
the P-curve cases as controls since both curves keep the same SHA-2 paths.
With one CPU, the four passes run sequentially. Supply two or four logical
CPU IDs on separate physical cores, e.g. `--cpu 6,12,22,28`, to run passes concurrently.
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
The report also accepts the [initial compressed JSON files](archive/SIGNATURES-INITIAL.md#reproduction).

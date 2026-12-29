# Benchmarks

Run these commands from the repository root. Use the same toolchain, target
and CPU settings for both sides of a comparison.

## Signature and hash comparisons

The [published run](SIGNATURES.md) compares four builds with `fast-keccak`
and `shared-shake` independently enabled or disabled. Select **Actions →
Full crypto benchmarks → Run workflow** to include `asm-keccak` and
`native-sha2` for all 16 combinations. The [manual workflow](../.github/workflows/crypto-benchmarks.yml)
also measures SHA-2, short Keccak inputs and cached leanSPHINCS signing.
Download its artifact for the report, raw measurements, logs and CPU details.

For a [local Linux run](#linux-comparison-suite), `check` validates fixtures,
`matrix` starts timing and `report` reads a saved session. Use a new directory
for each run. Add `--all` to `matrix` for all 16 builds.

```sh
bash benchmarks/compare.sh signatures check
bash benchmarks/compare.sh signatures matrix --session benchmarks/results/signatures
bash benchmarks/compare.sh signatures report benchmarks/results/signatures
```

Each of four passes uses five matched inputs and seven randomized rounds
per build. Passes run sequentially by default. Supply two or four CPU IDs
on distinct physical cores with `--cpu` to run passes concurrently.

| Workload | Reference | Operations |
| --- | --- | --- |
| leanSPHINCS | Pinned reference | Public key derivation, signing from a seed, encoded verification |
| ML-DSA-44 and 65 | RustCrypto and AWS-LC | Seed expansion, deterministic or randomized signing, encoded verification |
| SLH-DSA-SHAKE-128s, 256s and 256f | RustCrypto | Key generation, deterministic signing, encoded verification |
| P-384 and P-521 | RustCrypto | Key generation, randomized signing, uncompressed SEC1 and raw signature verification |
| Keccak-256 | Alloy | Single messages and four-message batches |
| SHAKE128 and SHAKE256 | RustCrypto | Split updates and reads across rate boundaries |

The [manifest](crypto/signatures/Cargo.toml) and [lockfile](crypto/Cargo.lock)
record the reference versions. Signature checks include cross-verification
and rejection of changed messages. The ML-DSA-65 digest case uses a
precomputed 32-byte digest and an empty context.

## Crate benchmarks

```sh
cargo bench --locked -p lean-sphincs --bench keccak_backend --features v160-parallel
cargo bench --locked -p lean-crypto --no-default-features --features ml-dsa,slh-dsa --bench dsa
cargo bench --locked -p lean-ecdsa --bench operations --all-features
cargo bench --locked -p lean-shake --bench shake
cargo bench --locked -p lean-keccak --bench short_inputs --features asm
```

The leanSPHINCS benchmark compares one-shot, cached and parallel signing.
Pool construction is outside the measurements. The DSA benchmark checks
encoded keys, deterministic and hedged signatures, and cross-verification
before timing. Append `-- --check` for those checks alone or `-- --quick`
for three samples. See [Keccak](../crates/keccak) for backend comparisons.

## Linux comparison suite

Use Bash 4.3+, jq 1.6+, awk, Git, GNU coreutils, util-linux and Rust 1.97.1
via rustup. Builds need a C compiler. Assembly builds also need Perl and patch.

| Preset | Operations |
| --- | --- |
| `native` | Key generation, signing, verification and public-key recovery |
| `backends` | Native operations with alternate hashing and recovery backends |
| `sphincs` | leanSPHINCS wire verification and rejection cases |
| `sphincs-full` | Also measure direct APIs, individual fixtures and hash kernels |
| `hashes` | Hash kernels across input sizes |
| `verifier` | Aggregate proof verification, excluding proof generation and program setup |

Use `plan` to inspect the selected jobs. Use a fresh session directory for
each run. The suite writes its measurements and report there.

```sh
bash benchmarks/compare.sh sphincs-full plan
bash benchmarks/compare.sh sphincs-full run --session benchmarks/results/sphincs
bash benchmarks/compare.sh sphincs-full report --session benchmarks/results/sphincs
```

For an interrupted `sphincs-full` run, repeat the run command with `--resume`.
It checks the sources, binaries and completed samples before continuing.
Use `--cpu N` to select an allowed logical CPU. See `bash benchmarks/compare.sh --help`
for sampling options and `bash benchmarks/verifier.sh --help` for proof workloads.

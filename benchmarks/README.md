# Benchmarks

Run these commands from the repository root. Use the same toolchain, target
and CPU settings for both sides of a comparison.

See the [signature and hash comparison](SIGNATURES.md) and the
[benchmark commands](SUITE.md#all-signature-profiles-and-hashes) for all eight profiles.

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

For an interrupted signature run, repeat the run command with `--resume`.
It checks the sources, binaries and completed samples before continuing.
Use `--cpu N` to select an allowed logical CPU. See `bash benchmarks/compare.sh --help`
for sampling options and `bash benchmarks/verifier.sh --help` for proof workloads.

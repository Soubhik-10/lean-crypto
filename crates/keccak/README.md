# Keccak-256 backends

`lean-keccak` compares scalar Rust, direct assembly and parallel Keccak-256
implementations. The [four-message kernel](../sphincs/src/hash/avx512.rs)
is available to leanSPHINCS through `fast-keccak`. Dispatch requires AVX2,
AVX-512F and AVX-512VL on x86-64. Other CPUs use the fallback path.

## Comparing backends

```sh
cargo bench -p lean-keccak --bench short_inputs --features asm
cargo bench -p lean-sphincs --bench keccak_backend --features asm-keccak
cargo bench -p lean-sphincs --bench keccak_backend --features asm-keccak,fast-keccak
```

The `x1` rows measure single-message latency. The `x4` rows give the time
per message across four inputs. Compare `node20` for leanSPHINCS and
`digest32` for full digests.

The [comparison workflow](../../.github/workflows/keccak-comparison.yml)
runs `bash crates/keccak/benchmarks/compare.sh` on Linux x86-64 and ARM64
with Rust 1.97.1, jq, binutils and Valgrind. Massif peaks include the
harness and process startup. Check the reported CPU dispatch before
comparing instrumented and timed builds.

The [four-lane proof](../../formal/FastKeccak/README.md) covers the round
and short-input contracts. The scalar leanSPHINCS proof excludes this backend.

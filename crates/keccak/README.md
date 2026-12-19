# Keccak experiments

This private workspace crate compares scalar Rust, direct assembly and parallel
Keccak-256 implementations. The selected four-message kernel lives in
`lean-sphincs/src/hash/avx512.rs`. It uses the full 24-round permutation with
native rotations and ternary logic. CPU and OS feature checks precede every
entry through the safe dispatcher.

`lean-sphincs` exposes the experiment through `fast-keccak`. On x86-64 with
AVX2, AVX-512F and AVX-512VL support, 160-v1 uses the accelerated kernel. Other
hosts use the existing SIMD fallback. The 144-bit profile retains its existing
backend. Scalar and direct assembly candidates remain here for comparison.

Run the primitive comparison with the following command.

```sh
cargo bench -p lean-keccak --bench short_inputs --features asm
```

Run complete 160-v1 operations before and after enabling the experiment.

```sh
cargo bench -p lean-sphincs --bench keccak_backend --features v160,asm-keccak
cargo bench -p lean-sphincs --bench keccak_backend --features v160,asm-keccak,fast-keccak
```

Both commands use the same target settings. The portable build intentionally
has no `RUSTFLAGS`. Compiling the existing backend for a native AVX-512 CPU
already improves it substantially, so its gains from dispatch are smaller.
Native AVX-512 builds keep the existing backend for 160-v1.

On an AMD Ryzen 9 8940HX with Rust 1.97.1, Thin LTO and one codegen unit,
portable builds produced the following medians. Each operation has seven
samples in one process. Verification samples contain 100 operations. CPU
affinity was unrestricted. Both configurations enabled `asm-keccak`.

| 160-v1 operation | Existing backend | `fast-keccak` | Speedup |
| --- | --- | --- | --- |
| Key generation | 203.411 ms | 67.029 ms | 3.03× |
| One-shot signing | 238.520 ms | 92.175 ms | 2.59× |
| Cached signing | 34.207 ms | 25.473 ms | 1.34× |
| Verification | 309 µs | 127 µs | 2.43× |

The [raw results](benchmarks/portable.csv) include the minimum and maximum.
These measurements apply to this host and build. ARM64 performance was not
measured. The tested scalar, direct assembly and eight-lane candidates did not
improve on the strongest existing paths, so they were not selected for 160-v1.

Tests compare known answers, every input length through 4,096 bytes, independent
SIMD lanes, rate-boundary padding and complete signature fixtures. The portable
fallback is tested directly too. This experimental intrinsic implementation is
outside the current source certificate.

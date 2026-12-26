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

See the [hosted Linux results](benchmarks/linux.md) for the ARM64 assembly
regression, x86-64 dispatch comparison and process-stack measurements.

Run the primitive comparison with the following command.

```sh
cargo bench -p lean-keccak --bench short_inputs --features asm
```

For the complete Linux comparison run `bash crates/keccak/benchmarks/compare.sh`
with Rust 1.97.1, jq, binutils and Valgrind. The [comparison job](../../.github/workflows/keccak-comparison.yml)
runs this script on x86-64 and ARM64 on manual dispatch or changes to the
comparison driver itself. It uses the portable target settings on each host.
ARM64 has no x86 batch or `fast-keccak` dispatch. The single-message assembly
comparison uses the implementation reported by `sha3-asm`.

Run the timing binaries directly first. Executable sizes include the benchmark
driver and the linked runtime. The second pass uses Massif with stack tracking
and heap tracking disabled. It exercises one set of fixtures without collecting
timings. Peaks include the harness, process startup and library calls. They are
observations under instrumentation, not production bounds. Check the reported
backend for each pass because Valgrind can expose different CPU features.

The `x1` rows measure single-message latency. The `x4` rows report time per
message across four distinct inputs, including two pairs on SSE2. Compare
`node20` rows for 160-v1 and use `digest32` as a full-digest control.

Run complete 160-v1 operations before and after enabling the experiment.

```sh
cargo bench -p lean-sphincs --bench keccak_backend --features v160,asm-keccak
cargo bench -p lean-sphincs --bench keccak_backend --features v160,asm-keccak,fast-keccak
```

Use the same target settings for both commands. Record the CPU, OS, compiler
version, `RUSTFLAGS` and reported backend with each result. Leave `RUSTFLAGS`
unset for a portable build. Native AVX-512 builds keep the existing SIMD
backend for 160-v1 even with `fast-keccak`. The end-to-end harness uses seven
distinct seed and message pairs and checks correctness outside each timer.

The historical medians below used one fixed seed and message on an AMD Ryzen
9 8940HX with Rust 1.97.1, Thin LTO and one codegen unit. Each operation had
seven samples in one process, with 100 operations per verification sample.
CPU affinity was unrestricted. Both portable builds enabled `asm-keccak`.

| 160-v1 operation | Existing backend | `fast-keccak` | Speedup |
| --- | --- | --- | --- |
| Key generation | 203.411 ms | 67.029 ms | 3.03× |
| One-shot signing | 238.520 ms | 92.175 ms | 2.59× |
| Cached signing | 34.207 ms | 25.473 ms | 1.34× |
| Verification | 309 µs | 127 µs | 2.43× |

The [raw results](benchmarks/portable.csv) include the minimum and maximum.
These measurements apply to this host and build. This historical run
covered x86-64 only. The scalar, direct assembly and eight-lane candidates did not
improve on the strongest existing paths, so they were not selected for 160-v1.

Tests compare known answers, every input length through 4,096 bytes, independent
SIMD lanes, rate-boundary padding and complete signature fixtures. The portable
fallback is tested directly too. The separate [four-lane proof](../../formal/FastKeccak/README.md) checks
the extracted round and short-input contracts under explicit assumptions.
This backend remains outside the 144-bit source certificate.

# SLH-DSA verification

On x86-64, the existing Keccak lanes process two independent hashes with
SSE2 or four with AVX2. The compiler target selects the width. Other targets
retain scalar verification. Neither path allocates.

* WOTS+ works on windows of 16 signature elements. Each lane advances from
  its public digit to step 15, using its own chain and step address. A
  completed chain frees its slot. The last partial group and the checksum
  use the scalar walk. Endpoints enter the public key hash in chain order.
* FORS advances a group of authentication paths one level at a time. Each
  lane keeps the tree-global index and orders siblings by the corresponding
  index bit. A 32-byte seed, address and two children fill 128 of SHAKE256's
  136 rate bytes. The suffix and final bit then occupy the same word.
  Roots enter the hash in signature order, with any residual paths verified
  individually.

## Measurements

Local wall time on an Intel Core i5-1340P, Windows x86-64, logical CPU 4.
Rust 1.97.1, `-O`, target feature `+sse2` or `+avx2`. Inputs were the
[checked-in NIST fixtures](../crates/crypto/tests/vectors/README.md), one
per variant, using the embedded public key and original message and context.
These results depend on public chain lengths and host load. Other builds
and tests ran on the same machine. CPU frequency was uncontrolled.

For the four modes, compile the same code with each new x86 block in
`wots_recover` and `Params::verify` enabled or disabled independently.
Disabling a block selects its existing scalar path. The local harness linked
all four variants under distinct crate names. It rotated and reversed their
order in three runs of 48 rounds each. The table shows median time per
`verify_with_context` in batches of 12. Key import, setup and warmup ran
outside timing. The last columns give median relative savings within the
same round, comparing both optimizations against each control. All 144
rounds per configuration are included.

| Target | SHAKE | Scalar µs | WOTS+ µs | FORS µs | Both µs | Paired saving over scalar | Paired saving over WOTS+ |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SSE2 | 128s | 813 | 590 | 787 | 565 | 30.3% | 3.8% |
| SSE2 | 256s | 1,778 | 1,256 | 1,724 | 1,188 | 32.1% | 4.5% |
| SSE2 | 256f | 3,490 | 2,409 | 3,459 | 2,355 | 32.2% | 2.2% |
| AVX2 | 128s | 835 | 519 | 814 | 484 | 41.9% | 6.3% |
| AVX2 | 256s | 1,806 | 1,063 | 1,746 | 973 | 45.5% | 8.0% |
| AVX2 | 256f | 3,517 | 1,997 | 3,471 | 1,919 | 45.7% | 4.5% |

## Paired controls

WOTS+ accounts for most of the reduction. Host load varied across runs,
and the small FORS-only effect is noisy. The last column counts rounds
in which adding FORS improved on WOTS+ alone.

| Target | SHAKE | Both vs scalar, runs 1 / 2 / 3 | Both vs WOTS+, runs 1 / 2 / 3 | Faster than WOTS+ |
| --- | --- | ---: | ---: | ---: |
| SSE2 | 128s | 30.2% / 30.2% / 30.7% | 3.9% / 3.6% / 3.7% | 114/144 |
| SSE2 | 256s | 32.5% / 31.7% / 32.0% | 3.8% / 4.4% / 4.7% | 122/144 |
| SSE2 | 256f | 32.8% / 32.3% / 31.1% | 2.5% / 2.3% / 0.7% | 100/144 |
| AVX2 | 128s | 41.9% / 42.3% / 40.3% | 7.7% / 5.0% / 6.7% | 107/144 |
| AVX2 | 256s | 46.5% / 46.1% / 43.7% | 8.3% / 8.1% / 6.8% | 123/144 |
| AVX2 | 256f | 45.3% / 45.7% / 45.9% | 4.1% / 4.4% / 5.2% | 120/144 |

A separate instrumented build timed WOTS+ across all layers and FORS
leaf hashing, climbing and root compression. Cells show scalar / both
in µs per verification, median of 16 batches of 24 calls. Timers cover
each group or scalar path, including the public hash updates in the
compression column. Instrumentation affects short stages in particular.

| Target | SHAKE | WOTS+ | Leaves | Climbing | Root compression |
| --- | --- | ---: | ---: | ---: | ---: |
| SSE2 | 128s | 741.4 / 516.4 | 5.2 / 3.5 | 64.0 / 39.6 | 1.6 / 1.4 |
| SSE2 | 256s | 1,615.0 / 1,058.5 | 8.3 / 5.2 | 119.2 / 69.1 | 2.9 / 2.4 |
| SSE2 | 256f | 3,246.9 / 2,158.6 | 13.0 / 8.6 | 120.3 / 72.9 | 4.2 / 3.7 |
| AVX2 | 128s | 746.7 / 419.6 | 5.3 / 2.8 | 64.9 / 32.0 | 1.6 / 1.2 |
| AVX2 | 256s | 1,599.9 / 865.3 | 8.5 / 4.1 | 118.3 / 55.6 | 2.9 / 2.2 |
| AVX2 | 256f | 3,268.7 / 1,815.7 | 13.3 / 6.6 | 120.3 / 56.7 | 4.2 / 3.3 |

## Code and stack

The following separate single-mode executables each verify all three
fixtures. Code is the entire linked `.text` section in bytes from
`llvm-size -A`, including the same test driver and Rust runtime. An
application that also signs can already link the SIMD permutation.
Stack is the deepest observed write in bytes, measured on a separate
build by painting 32 KiB before one valid verification and scanning in
eight-byte words afterward. Values include call overhead (40 bytes for
the empty probe) and saved registers. They exclude preallocated fixture
and key storage. Untouched frame space and coincident marker values can
be missed, so the figures are lower bounds on peak stack.

| Target | Mode | Code | Stack, 128s | Stack, 256s / 256f |
| --- | --- | ---: | ---: | ---: |
| SSE2 | Scalar | 115,510 | 3,568 | 3,696 |
| SSE2 | WOTS+ | 127,030 | 4,144 | 4,528 |
| SSE2 | FORS | 128,470 | 3,600 | 3,728 |
| SSE2 | Both | 140,214 | 4,080 | 4,464 |
| AVX2 | Scalar | 116,118 | 3,456 | 3,536 |
| AVX2 | WOTS+ | 127,686 | 4,928 | 5,344 |
| AVX2 | FORS | 128,118 | 5,056 | 5,216 |
| AVX2 | Both | 141,254 | 5,056 | 5,216 |

The WOTS+ window holds 256 or 512 bytes of nodes. A FORS group holds at
most two children per lane (64–256 bytes total). Both reuse the existing
400- or 800-byte packed permutation state. These stages run sequentially.

## Choice of hash implementation

Earlier prototypes used different code and are excluded from these tables.
One passed an optional second child to the signing hot path. Another
inlined the entire kernel into each caller. In two runs of the latter,
adding FORS on AVX2 changed latency by +14.76% and −6.05% for 256s,
and +18.58% and −3.26% for 256f. A mutable packing cursor also grew the AVX2
32-byte kernel from 112 to 168 assembly instructions in a local build.

The final implementation keeps the one-input function out of line and
specializes its packing at the call site inside that function. With
`rustc +1.97.1 -O --emit=asm`, the instructions in `short_nodes` matched
the original implementation at `4ffa0d1` after normalizing local labels
and constant-pool references, for both widths and both node sizes.
This check covers the kernel only.

## Checks

The chain test covers both chain counts, digits 0 and 15, staggered lane
refills, checksums and a full 64-bit tree address. FORS tests compare every tree's recovered
root against scalar climbing, including the last indices, and check
rejection of changed selected values, corrupt siblings and truncation.
The public vector tests cover all three parameter sets. Repeat these on
an AVX2-capable host with `RUSTFLAGS="-C target-feature=+avx2"`.

```sh
cargo +1.97.1 test --release --locked -p lean-slh-dsa
cargo +1.97.1 test --release --locked -p lean-crypto --no-default-features --features slh-dsa --test dsa
```

The local scalar WebAssembly probe checked all three fixtures and the
same corruption classes. The existing Lean checks cover the pinned
interfaces and selected algorithm properties. SIMD equivalence here
relies on the differential tests.

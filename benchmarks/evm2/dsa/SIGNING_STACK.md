# Signing into caller-provided storage

For SHAKE-256f on Windows x64 with SSE2, signing into a reusable buffer
reduced the observed peak from 105,104 to 5,360 bytes. The caller still
needs 49,856 bytes of destination storage. A stack-allocated destination
adds to the caller's own frame.

Both families accept an exact-length destination through
`sign_with_context_into` or `sign_randomized_into`. A context over 255
bytes or a wrong output length fails before any RNG request or output
write. The prepared SLH-DSA key supports both methods.

All tables use **direct / trait / buffer** order. Direct obtains an owned
signature through `sign_with_context`. Trait uses `Signer::sign`. Both copy
the signature into the same destination that `sign_with_context_into`
fills directly. The cached SLH-DSA rows use **owned / buffer** order on a
`PreparedSigningKey`. Key creation, output allocation and top-tree
preparation are outside each measurement.

## Fixtures and error checks

The probes sign 32-byte messages deterministically with empty context.
Each method must reproduce the owned signature, which is checked with
the corresponding public key. Only public test fixtures are used.

* ML-DSA uses the seed from the buffer tests and repeated message bytes
  1, 9 and 17 (decimal). In a separate diagnostic build, recording `nonce / L` on
  acceptance gave 3, 0 and 18 retries for ML-DSA-44 and 0, 2 and 13 for
  ML-DSA-65. Each set produced the same peak at all three retry counts.
* SLH-DSA uses the published signing keys in the
  [test vectors](../../../crates/crypto/tests/vectors/README.md) and a
  repeated message byte of `0x11`.

The buffer tests compare deterministic and fixed-entropy signatures for
all five sets. They check invalid lengths, invalid context, a partially
filled RNG failure and preservation of the destination. The cache tests
cover both signing modes. An opt-in ML-DSA-44 test sets the response bound
to zero to force rejection through all 16,384 attempts in the shared
signing loop. The output keeps its sentinel bytes on exhaustion. This
exercises a forced error path under test parameters.

```sh
cargo +1.97.1 test --release --locked -p lean-ml-dsa --lib exhaustion_preserves_output -- --ignored
cargo +1.97.1 test --release --locked -p lean-crypto --no-default-features \
  --features ml-dsa,slh-dsa --test dsa_signing_buffers
cargo +1.97.1 test --release --locked -p lean-slh-dsa --test top_tree_cache
```

## Optimized caller frames

These are assembly counts in bytes for Rust 1.97.1, opt-level 3, default
target features, without cross-crate LTO. Each frame includes register
saves and excludes deeper calls, incoming return address on x64 and the
destination. In both builds, every owned wrapper made two signature-sized
copies on success. Each buffer wrapper made zero.

| Parameter set | Output | Windows x64 | Cortex-M |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 2,420 | 4,952 / 4,904 / 72 | 4,896 / 4,880 / 40 |
| ML-DSA-65 | 3,309 | 6,744 / 6,680 / 72 | 6,680 / 6,656 / 40 |
| SHAKE-128s | 7,856 | 15,848 / 15,784 / 104 | 15,784 / 15,752 / 40 |
| SHAKE-128s cached | 7,856 | 15,864 / 104 | 15,792 / 40 |
| SHAKE-256s | 29,792 | 59,720 / 59,656 / 104 | 59,656 / 59,624 / 40 |
| SHAKE-256s cached | 29,792 | 59,736 / 104 | 59,664 / 40 |
| SHAKE-256f | 49,856 | 99,848 / 99,784 / 104 | 99,784 / 99,752 / 40 |
| SHAKE-256f cached | 49,856 | 99,864 / 104 | 99,792 / 40 |

The x64 wrappers save 40 / 24 / 0 bytes of registers, or 56 / 0 when
cached. The extra 16 bytes for the cached owned wrapper are in its
allocated frame. Cortex-M saves 32 / 32 / 16 for ML-DSA, 32 / 32 / 8
for SLH-DSA and 36 / 8 when cached. Count x64 SEH allocations and
pushes, or ARM `.pad` and `.save` directives, and inspect `memcpy` calls.
No Cortex-M board was available to measure elapsed time or stack peaks.

```sh
target=thumbv7em-none-eabi  # also x86_64-pc-windows-msvc
cargo +1.97.1 build --locked --release -p lean-crypto --no-default-features \
  --features ml-dsa,slh-dsa --target "$target" --target-dir target/frames
release="target/frames/$target/release"
rustc +1.97.1 --edition=2024 --crate-type=rlib -C opt-level=3 --target "$target" \
  -L "dependency=$release/deps" --extern "lean_crypto=$release/liblean_crypto.rlib" \
  --emit "asm=$release/wrappers.s" benchmarks/evm2/dsa/signing_stack.rs
```

## Observed stack peaks on the host

The following byte counts include the call-site wrapper and simultaneous
signing, hashing and permutation frames. The trait implementation has
a separate frame for returning the owned signature in this build. A
small difference in caller frames can hide a much larger difference in
whole-call peaks.

| Parameter set | Scalar | SSE2 | AVX2 |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 24,192 / 26,704 / 19,312 | 24,096 / 26,608 / 19,216 | 24,432 / 26,944 / 19,552 |
| ML-DSA-65 | 31,120 / 34,496 / 24,448 | 31,024 / 34,400 / 24,352 | 31,328 / 34,704 / 24,656 |
| SHAKE-128s | 20,704 / 28,656 / 4,960 | 20,800 / 28,752 / 5,056 | 21,632 / 29,568 / 5,888 |
| SHAKE-128s cached | 20,720 / 4,960 | 20,816 / 5,056 | 21,632 / 5,888 |
| SHAKE-256s | 64,928 / 94,816 / 5,312 | 64,976 / 94,864 / 5,360 | 65,728 / 95,616 / 6,112 |
| SHAKE-256s cached | 64,944 / 5,312 | 64,992 / 5,360 | 65,760 / 6,112 |
| SHAKE-256f | 105,056 / 155,008 / 5,312 | 105,104 / 155,056 / 5,360 | 105,856 / 155,808 / 6,112 |
| SHAKE-256f cached | 105,072 / 5,312 | 105,120 / 5,360 | 105,888 / 6,112 |

Caller-owned keys occupy 34,176 / 56,320 bytes for ML-DSA-44 / 65 and
64 / 128 / 128 bytes for SHAKE-128s / 256s / 256f on x64. Prepared SLH-DSA
also borrows 16,352 / 16,320 / 960 bytes of public nodes and uses a
24-byte handle. Those objects and the destination are excluded. Scratch
inside the measurements includes ML-DSA's response and commitment arrays
and, on x64 SIMD paths, 400 / 800 bytes of packed Keccak state plus
two / four live hash values. Compiler optimization and spills affect how
these objects contribute to the peak.

The driver records a baseline stack marker immediately before each call.
Rust's `-Zinstrument-mcount` invokes the same hook after instrumented
function prologues. The lowest marker gives the deepest observed nested
call. The hook uses one relaxed atomic minimum, 8 bytes of frame and an
8-byte return address on this target. Calling it at the baseline cancels
that fixed depth. Instrumentation can still add frame pointers, spills and
outgoing call space. Uninstrumented runtime and system functions can
escape observation. These figures apply to the tested inputs and build,
and do not establish a production stack bound.

A separate untimed run reused the counting allocator in
[`dsa.rs`](../../../crates/crypto/benches/dsa.rs) around each wrapper
after setup. It observed zero allocations or reallocations in all 33
calls per build. The allocator was absent from the peak and timing runs.

## Host latency

Median milliseconds across seven groups, rotating method order within
each group. Each group averaged 32 ML-DSA signatures or one SLH-DSA
signature per method. The ML-DSA suffix is the message byte. The driver
also prints the observed range in nanoseconds. Runs shared a busy host,
so the timing data support only a smoke comparison.

| Parameter set | Scalar | SSE2 | AVX2 |
| --- | ---: | ---: | ---: |
| ML-DSA-44 / 1 | 0.242 / 0.229 / 0.242 | 0.262 / 0.360 / 0.292 | 0.162 / 0.167 / 0.172 |
| ML-DSA-44 / 9 | 0.078 / 0.078 / 0.078 | 0.082 / 0.092 / 0.102 | 0.103 / 0.060 / 0.113 |
| ML-DSA-44 / 17 | 1.188 / 1.167 / 1.182 | 1.157 / 1.154 / 1.146 | 0.796 / 0.744 / 0.759 |
| ML-DSA-65 / 1 | 0.103 / 0.117 / 0.116 | 0.168 / 0.167 / 0.118 | 0.066 / 0.064 / 0.061 |
| ML-DSA-65 / 9 | 0.308 / 0.296 / 0.279 | 0.331 / 0.311 / 0.294 | 0.162 / 0.158 / 0.156 |
| ML-DSA-65 / 17 | 1.018 / 1.029 / 1.026 | 2.245 / 2.485 / 1.889 | 0.690 / 0.732 / 0.705 |
| SHAKE-128s | 977.9 / 995.3 / 1000.9 | 727.1 / 712.0 / 732.9 | 527.1 / 519.5 / 568.5 |
| SHAKE-128s cached | 707.9 / 741.2 | 725.2 / 742.5 | 487.8 / 495.8 |
| SHAKE-256s | 1294.0 / 1361.7 / 1261.8 | 1212.3 / 1210.1 / 1261.4 | 819.2 / 857.4 / 840.4 |
| SHAKE-256s cached | 950.6 / 938.8 | 975.4 / 1020.0 | 624.6 / 614.2 |
| SHAKE-256f | 107.2 / 107.5 / 107.3 | 102.7 / 98.0 / 103.0 | 70.7 / 74.0 / 71.8 |
| SHAKE-256f cached | 101.8 / 101.6 | 93.0 / 94.2 | 62.4 / 61.6 |

## Reproducing the host runs

Intel Core i5-1340P, Windows x64, rustc 1.100.0-nightly (`f7575a9da`),
Cargo 1.97.1, release profile, no cross-crate LTO. Runs used logical
processor 2. Use AVX2 only on supported hosts. The commands below use a
shell with the Rust tools on PATH. Build the driver without instrumentation
so its hook cannot recurse.

```sh
target=x86_64-pc-windows-msvc
cpu=sse2  # also avx2
probe=benchmarks/evm2/dsa/signing_stack.rs
for mode in peaks timings; do
  dir="target/$cpu-$mode"
  flags="-C target-feature=+$cpu"
  if [ "$mode" = peaks ]; then flags="$flags -Zinstrument-mcount"; fi
  RUSTC="$(rustup which --toolchain nightly rustc)" RUSTFLAGS="$flags" \
    cargo +1.97.1 build --locked --release -p lean-crypto --no-default-features \
    --features ml-dsa,slh-dsa --target "$target" --target-dir "$dir"
  release="$dir/$target/release"
  rustc +nightly --edition=2024 -C opt-level=3 -C "target-feature=+$cpu" \
    --cfg "signing_$mode" -L "dependency=$release/deps" \
    --extern "lean_crypto=$release/liblean_crypto.rlib" "$probe" -o "$release/probe.exe"
  "$release/probe.exe"
done
```

For the scalar comparison, the host retained its x64 ABI and SSE2 code
generation. In temporary copies of the two family source trees only,
replacing `target_feature = "sse2"` with `any()` in their conditional
compilation guards selected the portable implementation. The two
libraries and facade were rebuilt directly with rustc using the matching
SSE2 dependency artifacts and flags for each mode. These are host
measurements of the scalar code. The different build layout can affect
results even where the signing algorithm is identical.

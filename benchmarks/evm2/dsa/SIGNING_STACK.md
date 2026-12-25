# Signing into caller-provided storage

Both family APIs accept an exact-length buffer through `sign_with_context_into`
and `sign_randomized_into`. An invalid context or output length is rejected
before the signing code requests randomness or writes output. SLH-DSA
`PreparedSigningKey` accepts the same buffers while reusing its top tree.

SLH-DSA validates its arguments before the first write. ML-DSA writes output
after accepting a full attempt, so exhaustion leaves the buffer unchanged.
The integration tests exercise invalid lengths, invalid context, a partially
filled RNG failure, and byte agreement for all five parameter sets. Exhaustion
was checked by source inspection of the existing rejection loop.

## Optimized stack and copies

The recorded assembly and latency data come from the initial buffer
implementation based on main revision `2c9f3e8`. The SLH-DSA rows use
uncached signing.

The probe compares the family API, the shared `Signer` trait and the buffer
path. All three deliver the signature to an identical caller-provided slice.
The first two wrappers obtain an owned signature before copying it into
the slice. Measurements below include local storage and saved registers in
the wrapper and exclude the inbound return address, deeper frames and the
destination. They apply to optimized non-LTO builds with Rust 1.97.1.

| Parameter set | Output bytes | Windows x64 direct / trait / buffer | Cortex-M direct / trait / buffer |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 2,420 | 4,952 / 4,904 / 72 | 4,896 / 4,880 / 32 |
| ML-DSA-65 | 3,309 | 6,728 / 6,680 / 72 | 6,680 / 6,656 / 32 |
| SHAKE-128s | 7,856 | 15,832 / 15,784 / 88 | 15,776 / 15,752 / 32 |
| SHAKE-256s | 29,792 | 59,704 / 59,656 / 88 | 59,648 / 59,624 / 32 |
| SHAKE-256f | 49,856 | 99,832 / 99,784 / 88 | 99,776 / 99,752 / 32 |

Both owned wrappers make two full-signature copies in the generated assembly.
The buffer wrapper makes no full-signature copy. It passes the destination to
the same algorithm. ML-DSA retries reuse its algorithm frame.

With the top-tree cache API and batched WOTS+ integrated, a Rust 1.97.1
release recheck of SHAKE-256f measured 99,848 bytes for the direct wrapper
and 104 bytes for the buffer wrapper on x64. The Cortex-M wrappers used
99,784 and 40 bytes respectively. These counts include saved registers and
exclude the destination and the signing algorithm's own stack frames.

Reproduce the call-site assembly from the repository root. Set `target` to
`x86_64-pc-windows-msvc` or `thumbv7em-none-eabi` with the target installed.

```sh
cargo +1.97.1 build --locked --release -p lean-crypto --no-default-features \
  --features ml-dsa,slh-dsa --target "$target"
release="target/$target/release"
rustc +1.97.1 --edition=2024 --crate-type=rlib -C opt-level=3 --target "$target" \
  -L "dependency=$release/deps" --extern "lean_crypto=$release/liblean_crypto.rlib" \
  --emit asm benchmarks/evm2/dsa/signing_stack.rs
```

Read SEH stack allocations and saved registers on x64. Read padding and saved
registers in the ARM unwind directives on Cortex-M.


Separate single-codegen-unit assembly of the family crates gives the local
algorithm frames below. The 32-byte SLH parameter sets share the main signing
body. The values show the family signing frames that can be active together;
hashing and further callees add their own frames.

| Parameter set | Windows x64 local signing frames | Cortex-M local signing frames |
| --- | ---: | ---: |
| ML-DSA-44 | 22,008 | 21,864 |
| ML-DSA-65 | 28,168 | 25,400 |
| SHAKE-128s | 2,072 + 856 during WOTS+ | 1,904 + 720 during WOTS+ |
| SHAKE-256s and SHAKE-256f | 88 + 2,440 + 856 during WOTS+ | 40 + 2,032 + 720 during WOTS+ |

To reproduce the family assembly, run the following once with `family` set
to each of `lean-ml-dsa` and `lean-slh-dsa`, for each target.

```sh
cargo +1.97.1 rustc --locked --release -p "$family" --lib --target "$target" \
  -- -C codegen-units=1 --emit asm
```

The static evidence covers named frames. Whole-call peak stack and elapsed
time on Cortex-M hardware remain unmeasured.


## Host latency

Windows x64 on an Intel Core i5-1340P with Rust 1.97.1. Seven groups rotated
the three call paths and reused the same preallocated destination. All paths
signed the same input in each group. Each ML-DSA group averaged 64 operations.
Each SLH-DSA group ran one. Values are median milliseconds with the observed
range in brackets.

| Parameter set | Direct | Trait | Buffer |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 0.192 [0.163–0.221] | 0.193 [0.161–0.217] | 0.196 [0.156–0.220] |
| ML-DSA-65 | 0.324 [0.285–0.377] | 0.335 [0.286–0.467] | 0.319 [0.285–0.400] |
| SHAKE-128s | 957.7 [643.0–1,737.8] | 755.1 [643.4–1,567.2] | 816.7 [658.1–2,499.3] |
| SHAKE-256s | 1,382.1 [1,202.4–3,803.1] | 1,425.2 [1,098.4–2,874.7] | 1,363.9 [1,053.5–3,010.0] |
| SHAKE-256f | 113.25 [106.18–116.74] | 112.73 [106.81–123.25] | 112.27 [106.67–114.11] |

The wide overlap limits these timings to a smoke comparison. The demonstrated
benefit is reduced stack allocation and copying at the call site.

For a host timing run, first build the same feature set with `cargo test
--release --no-run` so Cargo builds the `chacha20` development dependency.
Use the matching `liblean_crypto-*.rlib` and `libchacha20-*.rlib` paths from
`target/release/deps` for `$crypto` and `$chacha`.

```sh
rustc +1.97.1 --edition=2024 -C opt-level=3 --cfg signing_timings \
  -L dependency=target/release/deps --extern "lean_crypto=$crypto" \
  --extern "chacha20=$chacha" benchmarks/evm2/dsa/signing_stack.rs
```

# Signing affine-coordinate experiment

Refs #121.

Retain the current production conversion. Optimized signing still computes the
discarded affine y-coordinate, but the private x-only candidate did not produce a
consistent latency improvement. P-384 message signing was slower in all three
paired runs without LTO and in two of three with thin LTO. The candidate remains
an [experimental patch](ecdsa-affine-x.patch), rather than a production API.

## Inputs and validation

The baseline uses production sources from
`7d9b80581a46d3d6410dc742fe3beae623de4022`, plus the same prehash-signing
benchmark addition used by the candidate. Both use the existing operation
benchmark's fixed private scalar, message and seeded ChaCha20 entropy stream.
Message signing includes hashing; prehash signing excludes hashing. Both include
caller RNG and nonce generation.

The candidate calls a private x-only conversion from `sign_digest`, using existing
field operations. It inverts and converts x before the same infinity check,
preserves point erasure before handling the result, and leaves nonce generation,
caller entropy, retry handling and public-key generation unchanged. Its patch
extends the existing exhaustive toy-curve test to compare x-only and full
conversion, including infinity and projective arithmetic results.

The candidate passed `cargo +1.97.1 test -p lean-ecdsa --locked` and
`cargo +1.97.1 clippy -p lean-ecdsa --locked --all-targets -- -D warnings`.
Existing tests cover exact same-entropy signatures against the independent
implementation, cross-verification, published fixtures for both curves,
message/prehash agreement, leading zeroes and allocation checks. Formatting and
`git diff --check` also passed.

## Optimized code and storage

Inspect the actual ChaCha20 signing instantiations of
`sign_prehash_with_rng`, rather than the full affine conversion used by key
generation. Both optimized IR and assembly retain the unused y conversion with
disabled LTO and thin LTO. Between the affine field inversion and the infinity
check, multiplication calls decrease from five to two for P-384 and from three to
one for P-521. P-521 conversion from Montgomery form is the identity. Inversion,
squaring and x conversion remain in the candidate.

| Profile | P-384 own frame, bytes | P-521 own frame, bytes | Whole benchmark text, bytes |
| --- | ---: | ---: | ---: |
| No LTO | 2808 → 2808 | 4504 → 4440 | 455734 → 455478 |
| Thin LTO | 2808 → 2808 | 4520 → 4424 | 477995 → 476923 |

Frame sizes are static allocations in the instantiated signing function's
prologue, excluding saved register pushes and callees; they are not peak call
stack measurements. Text sizes cover the entire operation benchmark, including
the independent reference implementation. They are not native signing symbol
sizes. Smaller code and fewer calls alone do not establish lower signing latency.

## Timing

Rust 1.97.1 (`8bab26f4f`, LLVM 22.1.6), default x86-64 target features, one
codegen unit. All four builds inherited
`RUSTFLAGS="-C link-arg=/INCREMENTAL:NO"`, confirmed in their Cargo fingerprints.
`bench-no-lto` disables LTO; `bench` uses thin LTO. Processor:
AMD Ryzen 9 8940HX, 16 cores and 32 logical processors. Each benchmark child used
logical processor 16 (affinity mask 65536) and AboveNormal process priority.
No host-wide settings were changed and no other task builds or benchmarks ran
during this measurement slot.

Each run reports a median of seven samples, each performing 32 operations. Three
paired runs per profile alternate baseline/candidate order: baseline first,
candidate first, baseline first. The first no-LTO pair completed the entire
harness. Later runs stopped after both curves' native and reference message and
prehash signing results had flushed, avoiding unrelated remaining verification
work. No later operation measurements are used here.

The table gives the median of three run medians, with their minimum and maximum,
in nanoseconds. [CSV data](ecdsa-affine-x.csv) contains all 48 native run medians;
`bench` denotes thin LTO. These are descriptive measurements, not confidence
intervals. Run variation remains substantial despite process affinity; processor
frequency was not independently logged. These runs do not demonstrate a reliable
speedup; a small regression cannot be dismissed, particularly for P-384 message
signing.

| Profile | Curve | Operation | Baseline median (range), ns | Candidate median (range), ns |
| --- | --- | --- | ---: | ---: |
| No LTO | P-384 | Message | 792918 (764003–796765) | 833790 (780818–862521) |
| No LTO | P-384 | Prehash | 784712 (764240–896228) | 826321 (787321–913821) |
| No LTO | P-521 | Message | 1257196 (1255568–1525925) | 1446684 (1334475–1483196) |
| No LTO | P-521 | Prehash | 1559325 (1257906–1738928) | 1497118 (1399371–1584271) |
| Thin LTO | P-384 | Message | 731806 (710909–843921) | 784525 (698228–901562) |
| Thin LTO | P-384 | Prehash | 760068 (718465–781034) | 711353 (697975–838575) |
| Thin LTO | P-521 | Message | 1148140 (1070243–1189871) | 1205762 (1071606–1320853) |
| Thin LTO | P-521 | Prehash | 1124756 (1071225–1253615) | 1179443 (1065953–1194550) |

P-384 message-signing paired changes were +2.20% to +8.25% without LTO and
−4.59% to +10.36% with thin LTO, where positive means slower. The paired median
changes were +5.15% and +6.83%, respectively. Further work should establish a
repeatable end-to-end benefit before adopting this conversion.

## Reproduction

Run from the repository root, with the experimental patch unapplied. Keep the
same benchmark source and compiler for baseline and candidate, and use separate
target directories:

```sh
export RUSTFLAGS='-C link-arg=/INCREMENTAL:NO'
cargo +1.97.1 rustc -p lean-ecdsa --locked --bench operations --profile bench-no-lto --target-dir target/affine-baseline -- --emit=llvm-ir,asm
cargo +1.97.1 rustc -p lean-ecdsa --locked --bench operations --profile bench --target-dir target/affine-baseline -- --emit=llvm-ir,asm
git apply benchmarks/experiments/ecdsa-affine-x.patch
cargo +1.97.1 test -p lean-ecdsa --locked
cargo +1.97.1 rustc -p lean-ecdsa --locked --bench operations --profile bench-no-lto --target-dir target/affine-candidate -- --emit=llvm-ir,asm
cargo +1.97.1 rustc -p lean-ecdsa --locked --bench operations --profile bench --target-dir target/affine-candidate -- --emit=llvm-ir,asm
git apply -R benchmarks/experiments/ecdsa-affine-x.patch
```

Run the emitted benchmark executables directly, sequentially, alternating
baseline and candidate order. Read the `signing` and `prehash signing` lines for
each curve. For comparable process configuration, use the affinity and priority
above. Inspect the emitted native signing assembly around its first field
inversion and subsequent infinity check; count the multiplication calls there.
Read own-frame allocations from function prologues and measure the same whole
benchmark executable with `llvm-size` for both variants.

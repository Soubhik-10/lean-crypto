# 160-v1 signing cleanup checks

Compared `e284a296d4c1b9208c607b23230f72225061959b` (stock) with the
cleanup change. Both builds matched the pinned public key and all 6,772
signature bytes for ordinary, cached and two-worker parallel signing.

## Bounded probe

The public API fixes the search budget at 2³². In **temporary copies only**,
append a final `limit: u64` argument to `sign`, `SigningKey::sign` and
`SigningKey::sign_parallel`. Pass it in place of `COUNTER_LIMIT` at the
existing calls to `sign_with_limit` and `sign_prepared`. Leave the searches
and all cleanup code unchanged. Build each copy with `v160-parallel` and
run this probe once per copy, linking the limited library as `bounded` and
the original unrestricted library as `stock`.

```rust
fn main() {
    use bounded::{B256, Message, SignError::*, SigningKey, ThreadPoolBuilder, sign};

    let seed = B256::repeat_byte(0x42);
    let msg = Message::repeat_byte(0x28);
    let expected = stock::sign(&seed, &msg).unwrap();
    let key = SigningKey::from_seed(&seed);
    let pool = ThreadPoolBuilder::new().num_threads(2).build().unwrap();
    for (limit, want) in [
        (461, Err(RandomizerExhausted)),
        (1129, Err(CounterExhausted { layer: 0 })),
        (2157, Err(CounterExhausted { layer: 1 })),
        (3101, Err(CounterExhausted { layer: 2 })),
        (3102, Ok(expected)),
    ] {
        assert_eq!(sign(&seed, &msg, limit), want);
        assert_eq!(key.sign(&msg, limit), want);
        assert_eq!(key.sign_parallel(&msg, &pool, limit), want);
    }
}
```

The chosen message first succeeds at randomizer attempt 461 and WOTS
counters 1129, 2157 and 3101 (all zero-based). Each exclusive limit
therefore reaches a different exit, including a rejection after both
lower layers have been written. Both copies passed every assertion. The
probe checks observable results. It cannot establish physical erasure.

## Whole-call measurements

Median milliseconds over eight paired rounds, stock → cleanup. The last
row uses unmodified entry points with the normal budget. Cached and
parallel calls reuse prepared keys and a prebuilt pool where applicable.

| Exit | Ordinary | Cached | Parallel |
| --- | ---: | ---: | ---: |
| Randomizer | 130.888 → 132.385 | 0.101 → 0.098 | 0.099 → 0.096 |
| Layer 0 | 140.325 → 139.349 | 8.763 → 8.697 | 8.552 → 8.756 |
| Layer 1 | 147.735 → 145.911 | 13.478 → 13.063 | 11.633 → 11.495 |
| Layer 2 | 153.268 → 151.338 | 18.693 → 18.558 | 14.722 → 15.229 |
| Success at 3102 | 156.706 → 158.509 | 19.598 → 18.735 | 15.628 → 15.340 |
| Normal success | 152.245 → 156.589 | 18.952 → 18.930 | 14.665 → 14.800 |

Normal-success paired differences ranged from −4.59 to +20.40 ms
ordinary, −1.68 to +7.22 ms cached and −3.15 to +2.06 ms parallel.
Each round rotated budget order and alternated which build went first.
These samples on a shared host do not resolve a consistent latency change.

Caller stack high-water observations in bytes, stock → cleanup.

| Exit | Ordinary | Cached | Parallel |
| --- | ---: | ---: | ---: |
| Randomizer | 86,480 → 86,464 | 13,888 → 13,872 | 13,888 → 13,872 |
| Layers 0–2 and limited success | 86,480 → 86,464 | 18,816 → 18,800 | 18,816 → 18,800 |
| Normal success | 86,448 → 86,448 | 18,800 → 18,800 | 18,816 → 18,800 |

In both builds the two parallel workers reached 8,640 and 7,392 bytes
once a lower XMSS tree ran. Randomizer and layer 0 errors occurred before any
pool work. No operation allocated or reallocated through the Rust
global allocator in the instrumented run. The observed depths show no
increase of a full signature frame.

The probe used Windows 11 build 26300, Intel Core i5-1340P, logical CPUs
2 and 4 for timing, `x86_64-pc-windows-msvc`, SSE2, two-lane Keccak,
`sha3` readers, opt-level 3, one codegen unit and no cross-crate LTO.
Timing used rustc 1.97.1 (`8bab26f4f`) with `Instant` around each
black-boxed call. A separate rustc 1.100.0-nightly (`f7575a9da`) build
instrumented the libraries and locked dependencies with
`-Zinstrument-mcount`. The uninstrumented driver recorded the deepest
callback address relative to the caller before each operation and each
worker before entering Rayon. This samples nested calls and excludes
the driver frame, reserved stack and uninstrumented runtime. These target-specific
observations do not bound stack usage.

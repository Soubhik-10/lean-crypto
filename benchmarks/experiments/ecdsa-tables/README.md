# ECDSA public tables and prepared verification

**Keep the existing API and tables for now.** Importing a compressed key
once with the native `VerifyingKey` beat both repeated import and the
encoded facade for every tested group of 8 or more messages on both
curves in all three runs. At 256 messages the time savings against the
facade were 7.4% on P-384 and 4.5% on P-521. The uncompressed key showed
no consistent advantage from importing once. A local prepared facade
adapter offered no consistent improvement over that native key across
curves and encodings.

At 256 messages, reusing both tables reduced time relative to native
import once in all three runs. The reductions in median time were 2.8%
and 4.6% for P-384 (uncompressed and compressed), and 5.6% and 2.6%
for P-521. The ranges overlap. Reusing just the generator table gave
less consistent results. Given the extra 1152 or 1728 bytes per cached
public key and the variation on this shared host, repeat on a quiet
machine before adopting a table cache.

[Raw samples](samples.csv) include every run. Percentages compare the
medians shown below using unrounded values.

## What each path pays for

All six paths start with the same encoded key and a slice of distinct
four-byte big-endian messages and raw signatures. A group includes its
first import, every required table construction, parsing every signature
and hashing every message once. No prehash is supplied to a timed group.

| Route | Key handling | Odd multiples |
| --- | --- | --- |
| wire | Production `verify`, repeated SEC1 import | Rebuild G and Q per message |
| facade | Production `Verifier` on `EncodedPoint` | Same as wire |
| once | Native `VerifyingKey`, one import | Rebuild G and Q per message |
| adapter | Local `Verifier` wrapper over the same prepared key | Same as once |
| generator | One import | Build G once per group, Q per message |
| both | One import | Build G and Q once per group |

G and Q denote the generator and public point. Each table contains eight
odd multiples. G can be shared across keys. Here each group pays its full
construction cost.
The candidate passes borrowed immutable tables to the original public window
scan. It keeps scalar arithmetic, exceptional point handling and the final
projective comparison. Only public verification inputs reach the trial tables. The local wrapper implements verification only. The compact encoded key, the signer's
associated key type, wire formats and production proofs are untouched.

## Checks before timing

The [driver](probe.rs) uses scalar 7 as a public test fixture and a
fresh ChaCha20 stream seeded with 32 bytes of `0x42` per curve. Each route
verifies all 256 signed messages for both SEC1 encodings. The driver compares
against the native wire verifier and the existing independent P-384 and
P-521 benchmark dependencies. It exercises
the complementary `n-s`, a different message, short and long signatures and
zero and out-of-range components. Invalid SEC1 cases run at the import
boundary because the facade only accepts typed points. The independent
P-384 parser accepted a 49-byte compact point with tag `05`. Both local
implementations reject that encoding. The independent comparison uses invalid tags, a truncated
point, infinity and out-of-range coordinates common to both policies.

The separate infinity check uses Q = G, prehash 1 and the valid scalar
pair (n−1, 1). The native, independent and table-based prehash verifiers
all reject the resulting point at infinity.

## Amortized whole groups

Values are microseconds per message including setup. Each cell gives the
median of three run medians and their [minimum–maximum]. Each run median
uses all seven samples. U means uncompressed SEC1 and C means compressed.

### P-384

| SEC1 | Count | wire | facade | once | adapter | generator | both |
| --- | --- | --- | --- | --- | --- | --- | --- |
| U | 1 | 426.4 [370.2–440.0] | 413.5 [374.7–422.8] | 421.9 [369.2–447.0] | 439.7 [377.9–440.4] | 451.9 [377.7–453.6] | 438.1 [373.9–451.0] |
| U | 8 | 421.5 [364.1–431.6] | 420.9 [374.7–428.1] | 406.5 [361.8–421.1] | 408.3 [365.7–436.4] | 406.0 [361.1–416.3] | 392.4 [347.4–396.6] |
| U | 64 | 415.5 [384.0–416.5] | 412.9 [371.1–417.9] | 400.2 [374.8–415.3] | 398.2 [385.3–413.4] | 401.2 [367.1–413.2] | 401.4 [355.7–401.6] |
| U | 256 | 406.1 [382.9–412.9] | 409.9 [381.8–415.4] | 411.8 [389.4–438.3] | 410.2 [376.5–412.4] | 409.4 [372.8–413.8] | 400.1 [366.4–405.4] |
| C | 1 | 443.2 [390.3–451.8] | 451.3 [434.9–468.2] | 440.6 [401.1–447.4] | 444.3 [414.0–445.6] | 445.7 [401.0–445.9] | 437.1 [387.3–445.2] |
| C | 8 | 459.7 [394.5–460.6] | 437.5 [395.3–454.6] | 418.5 [375.3–449.9] | 416.1 [390.9–426.5] | 419.7 [373.7–439.9] | 407.3 [357.3–418.7] |
| C | 64 | 443.9 [405.9–450.4] | 446.1 [393.9–450.4] | 413.8 [375.4–431.2] | 418.3 [365.6–432.6] | 405.3 [358.2–423.6] | 406.1 [355.6–409.7] |
| C | 256 | 439.6 [396.8–454.8] | 439.4 [409.9–459.0] | 407.0 [383.2–431.0] | 425.3 [373.9–451.0] | 402.5 [375.7–432.6] | 388.3 [366.5–407.3] |

### P-521

| SEC1 | Count | wire | facade | once | adapter | generator | both |
| --- | --- | --- | --- | --- | --- | --- | --- |
| U | 1 | 701.6 [641.6–741.8] | 703.8 [640.7–758.2] | 699.2 [691.7–754.9] | 700.8 [637.4–747.1] | 700.1 [657.8–753.0] | 702.8 [652.3–749.2] |
| U | 8 | 729.8 [648.5–735.0] | 708.2 [649.9–758.3] | 740.6 [657.5–741.5] | 723.4 [664.9–741.7] | 700.0 [674.8–720.8] | 703.6 [638.9–732.3] |
| U | 64 | 724.7 [648.6–770.9] | 708.0 [653.1–750.3] | 709.2 [650.1–772.1] | 714.8 [648.9–740.5] | 727.7 [644.0–732.2] | 710.2 [630.0–732.9] |
| U | 256 | 715.1 [666.7–830.4] | 724.7 [669.9–771.7] | 746.7 [674.4–782.8] | 718.8 [679.1–776.7] | 710.3 [677.3–770.2] | 704.5 [659.4–770.8] |
| C | 1 | 741.3 [691.2–813.4] | 755.2 [672.4–794.7] | 720.5 [686.6–797.2] | 730.7 [680.6–784.7] | 756.0 [699.8–775.8] | 728.9 [688.5–786.2] |
| C | 8 | 727.1 [671.5–843.8] | 725.4 [720.9–866.0] | 711.5 [656.4–809.8] | 720.8 [664.9–817.8] | 709.7 [654.6–802.7] | 718.1 [649.5–807.4] |
| C | 64 | 765.8 [693.8–829.6] | 740.4 [692.5–814.3] | 699.6 [661.3–791.1] | 708.2 [671.4–866.0] | 712.9 [658.4–802.3] | 689.7 [638.9–777.8] |
| C | 256 | 727.5 [708.7–780.4] | 734.2 [701.4–751.5] | 701.4 [684.2–732.3] | 701.7 [682.6–738.8] | 693.4 [665.9–727.7] | 683.4 [643.3–725.5] |

## Where reuse first helped

Each cell gives the first tested group of two or more messages where
the second route had a lower median in all three runs at that size
and every larger tested size. A dash means no consistent win. The
single-message case has no reuse. The table covers only the measured sizes.

| Comparison | P-384 U | P-384 C | P-521 U | P-521 C |
| --- | --- | --- | --- | --- |
| wire → once | – | 8 | – | 8 |
| facade → once | – | 8 | – | 8 |
| facade → adapter | – | 8 | – | 256 |
| once → adapter | 256 | – | – | – |
| once → generator | 256 | – | – | 256 |
| generator → both | 256 | 256 | – | 64 |
| once → both | 256 | 64 | 256 | 64 |

## Isolated operations

These are nanoseconds per operation, with the same aggregation as
above. Each sample repeats the operation the indicated number of times.
The prehash rows use the parsed signature and digest of message zero.
They use a single input, so their times need not add up to the group
measurements.

| Phase | Iterations | P-384 | P-521 |
| --- | --- | --- | --- |
| Import U | 4096 | 501 [432–545] | 360 [331–387] |
| Import C | 128 | 25823 [24379–26907] | 25714 [23819–29597] |
| Build G | 128 | 6914 [6666–7223] | 9147 [8249–9219] |
| Build Q | 128 | 7053 [6660–7807] | 8896 [8014–9628] |
| Parse signature | 4096 | 80 [78–84] | 91 [89–96] |
| Hash message | 4096 | 196 [177–213] | 195 [173–197] |
| Prehash verification, fresh G and Q | 32 | 423368 [382237–434125] | 697565 [667728–753856] |
| Prehash verification, reuse G | 32 | 424331 [368106–428550] | 685140 [622909–714259] |
| Prehash verification, reuse G and Q | 32 | 414878 [363178–419228] | 669328 [638496–709478] |

## Storage and whole-call stack

Measured object sizes in bytes on this target are as follows.

| Curve | EncodedPoint | VerifyingKey | Adapter | G table | Q table | VerifyingKey plus Q table |
| --- | --- | --- | --- | --- | --- | --- |
| P-384 | 112 | 240 | 240 | 1152 | 1152 | 1392 |
| P-521 | 144 | 360 | 360 | 1728 | 1728 | 2088 |

A caller can retain Q's table alone for verification. The trial builds it
from a prepared key on the stack. G needs only one copy across keys.
The common encoded input and message buffers belong to the caller.

Each size build exports one curve and group function in a Windows DLL.
File bytes include runtime and alignment. The `.text` column reports
the PE section's virtual size in bytes. Linking discards unused code,
so these are standalone sizes and depend on the toolchain and linker.

| Route | P-384 file | P-384 .text | P-384 stack | P-521 file | P-521 .text | P-521 stack |
| --- | --- | --- | --- | --- | --- | --- |
| wire | 148480 | 115535 | 8032 | 155648 | 121935 | 11888 |
| facade | 148480 | 115599 | 8128 | 155648 | 121999 | 11984 |
| once | 148480 | 115455 | 7952 | 155648 | 121871 | 11808 |
| adapter | 148480 | 115471 | 7952 | 155648 | 121871 | 11808 |
| generator | 148480 | 115407 | 6192 | 155136 | 121759 | 9424 |
| both | 148480 | 115407 | 6256 | 155136 | 121727 | 9504 |

Stack bytes are the drop from the uninstrumented driver's baseline to
the lowest `mcount` marker during a successful group, including import,
table setup, hashing and verification. Rust 1.100.0-nightly (`f7575a9da`)
instrumented the group library and its dependencies. All eight cases
per curve and route had the same peak. Instrumentation changes frame
layout, and uninstrumented runtime frames can escape observation.
Treat these values as observed peaks only.

## Measurement and reproduction

Run from the repository root on Windows x64 with Python 3.11+, Rust
1.97.1, the MSVC linker and a nightly toolchain supporting
`-Zinstrument-mcount`. The experiment uses existing locked dependencies.
[run.py](run.py) builds the unmodified operations benchmark dependencies
and compiles a separate copy of the ECDSA source under
`target/ecdsa-tables/candidate`. [groups.rs](groups.rs) is a separate
compiled library so the instrumented calls include the group setup itself.

```powershell
python -X utf8 benchmarks/experiments/ecdsa-tables/run.py prepare
foreach ($i in 1..3) {
    python -X utf8 benchmarks/experiments/ecdsa-tables/run.py measure --cpu 2
    Copy-Item target/ecdsa-tables/samples.csv "target/ecdsa-tables/run$i.csv"
}
```

The first command validates fixtures and writes `size.csv` and
`stack.csv` under `target/ecdsa-tables`. Each measurement writes
`samples.csv`. The checked-in CSV combines the three outputs with
a leading `run` column.
Use a fresh target directory if dependency features or compilers change.

These runs used base `e284a296d4c1b9208c607b23230f72225061959b`,
an Intel Core i5-1340P, Windows x64, default target features and the
default SHA-2 backend. Timings and size builds used Rust 1.97.1
(`8bab26f4f`), optimization level 3, one codegen unit, LTO off.
The probe ran at normal priority on logical CPU 2. The host was
11.2%, 25.3% and 20.0% busy on average across all 16 logical processors,
including this probe. Other coordinated measurements paused.
A two-thread Lean check overlapped the repeat runs. Background work,
CPU frequency and thermal state were uncontrolled.

Each group row has seven samples per run. Every sample runs
`ceil(32 / group size)` whole groups, with route order rotated each
round after one warmup message per route. Integer nanoseconds per
message are recorded before aggregation. The ranges describe variation
across runs on this host. They are sensitive to scheduling noise.

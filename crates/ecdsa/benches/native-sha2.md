# Native SHA-2 measurements

The `native-sha2` feature remains opt-in. The reference is `sha2` 0.11.3;
the default ECDSA implementation continues to use it.

The measurement host is an AMD Ryzen 9 8940HX with Radeon Graphics, with
16 cores and 32 logical processors. The compiler is rustc 1.97.1
(`8bab26f4f`, 2026-07-14), LLVM 22.1.6, using the x86-64 MSVC target.
The `bench` profile uses optimization level 3, Thin LTO and one codegen unit.
The inherited `RUSTFLAGS` are `-C link-arg=/INCREMENTAL:NO`; there are no
CPU-feature or backend overrides. The reference keeps
its runtime AVX2/BMI1/BMI2 detection; the native implementation is portable Rust.

Reproduce the two ECDSA variants and the separate hash comparison:

```sh
cargo +1.97.1 bench -p lean-ecdsa --bench operations --locked
cargo +1.97.1 bench -p lean-ecdsa --bench operations --features native-sha2 --locked
cargo +1.97.1 bench -p lean-ecdsa --bench hashes --features native-sha2 --locked
```

Hash samples time 4096 digests each. Each operation benchmark samples 32
operations, except the existing grouped key-reuse cases. Backend order
alternates across seven samples. Reported times are nanoseconds per operation,
with median and minimum/maximum across those seven samples. The complete
ECDSA comparisons also retain the independent curve reference; the default
versus native hash comparison uses the `lean-ecdsa` lines from separate builds.
No other compilation or benchmark jobs run during the timed slot.
All timed processes use logical CPU 16 (affinity mask 65536) and AboveNormal
priority. The operation executables run in default/native/native/default order.

## Hashing

Each entry is `median (minimum..maximum)` in nanoseconds.

| Digest | Bytes | Native | `sha2` |
| --- | ---: | ---: | ---: |
| SHA-384 | 0 | 590 (587..637) | 393 (392..394) |
| SHA-384 | 32 | 592 (591..641) | 393 (392..397) |
| SHA-384 | 128 | 1096 (1095..1097) | 723 (719..725) |
| SHA-384 | 4096 | 16865 (16854..16933) | 9828 (9823..9876) |
| SHA-512 | 0 | 590 (588..591) | 397 (395..399) |
| SHA-512 | 32 | 592 (590..594) | 396 (394..399) |
| SHA-512 | 128 | 1096 (1095..1098) | 727 (719..745) |
| SHA-512 | 4096 | 16940 (16867..17313) | 9849 (9834..9957) |

The native state occupies 224 bytes for either digest, compared with 208 bytes
for `sha2`. The native implementation is slower at every measured length.

## ECDSA

These are the same curve implementation with the default or native hash.
Each entry gives the two pass medians followed by the minimum/maximum over
all fourteen samples; every number is in nanoseconds. Small verification
differences also occur on the prehash path, which does not hash the message;
they should not be interpreted as hashing improvements.

| Curve | Operation | Default `sha2` | Native SHA-2 |
| --- | --- | ---: | ---: |
| P-384 | 25-byte sign | 695956 / 696643 (695206..700543) | 704043 / 708037 (702743..712615) |
| P-384 | 25-byte verify | 852253 / 853159 (851012..872056) | 852496 / 852781 (851443..853531) |
| P-384 | Prehash sign | 695837 / 697087 (694321..776287) | 702706 / 708081 (702490..711206) |
| P-384 | 4096-byte sign | 706109 / 706468 (704803..712646) | 719878 / 724621 (719090..727921) |
| P-384 | 4096-byte verify | 880121 / 879650 (879087..884165) | 886231 / 886812 (885243..889993) |
| P-384 | Prepared prehash verify | 859171 / 850650 (850156..862403) | 850225 / 850312 (849321..852453) |
| P-521 | 25-byte sign | 1067959 / 1071156 (1065418..1074834) | 1076046 / 1075640 (1074368..1078737) |
| P-521 | 25-byte verify | 1283184 / 1285459 (1281796..1297981) | 1281250 / 1281978 (1280593..1288325) |
| P-521 | Prehash sign | 1067178 / 1069831 (1064618..1075653) | 1069056 / 1073996 (1068606..1077306) |
| P-521 | 4096-byte sign | 1076675 / 1081856 (1075234..1085487) | 1091934 / 1092425 (1089656..1095840) |
| P-521 | 4096-byte verify | 1301546 / 1304084 (1300540..1310687) | 1306387 / 1306706 (1305731..1309790) |
| P-521 | Prepared prehash verify | 1281725 / 1286871 (1279509..1312459) | 1282721 / 1280084 (1278300..1284003) |

**Historical comparison limit.** Both independent 4096-byte verification
rows below reused a parsed key. The corresponding lean-ecdsa rows included
SEC1 import. Both parsed each signature. Only the comparison between the two
lean-ecdsa hash backends used matched key handling. New runs label the
corrected operation `4096-byte verification from bytes` and import the
same key on both sides, as in the short-message `verification` row.

For context, the independent curve reference in the first native pass gives
these medians and seven-sample ranges, also in nanoseconds:

| Curve | Operation | Independent curve reference |
| --- | --- | ---: |
| P-384 | 25-byte sign | 1199271 (1198562..1201087) |
| P-384 | 25-byte verify | 1281131 (1280200..1282762) |
| P-384 | Prehash sign | 1199809 (1198431..1203468) |
| P-384 | 4096-byte sign | 1207950 (1207003..1211725) |
| P-384 | 4096-byte verify | 1301725 (1300631..1302043) |
| P-384 | Prepared prehash verify | 1279121 (1278434..1281996) |
| P-521 | 25-byte sign | 962190 (960853..963587) |
| P-521 | 25-byte verify | 988946 (987721..991884) |
| P-521 | Prehash sign | 962115 (961115..964790) |
| P-521 | 4096-byte sign | 971778 (970584..973165) |
| P-521 | 4096-byte verify | 1009343 (1008465..1010609) |
| P-521 | Prepared prehash verify | 986950 (986237..991775) |

Prehash signing still exercises RFC 6979's digest, so selecting the native
backend affects it even though the caller supplies the message digest.

## Size, stack and remaining measurements

The complete operation executable's `.text` section is 494459 bytes with
the default hash and 554395 bytes with the native hash, a 59936-byte increase.
These sizes include both curves, independent references and the benchmark
harness. They are not standalone digest code sizes.

The native compression function's emitted assembly reserves 280 bytes and
saves eight 64-bit registers (64 bytes). Finalization reserves 32 bytes and
saves three registers (24 bytes). These are static function frames from the
same compiler and benchmark profile, excluding return addresses and caller
frames. They do not measure peak signing or verification stack usage.

ARM64 timing, accelerated ARM64 comparison, isolated digest code size and
whole-call peak stack measurements remain pending. These measurements do
not justify changing the default backend. Formal integration remains separate
from the implementation and differential tests.

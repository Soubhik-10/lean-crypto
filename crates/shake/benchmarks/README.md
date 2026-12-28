# Shared SHAKE measurements

The [split-stream experiment](SPLIT.md) uses the corrected benchmark to
compare four scalar loop variants. Its timings are separate from the
historical shared-backend comparison below.

Measured on AMD Ryzen 9 8940HX, with processes run sequentially, pinned to
logical processor 16 at AboveNormal priority. Executables were compiled with
`cargo +1.97.1`, Thin LTO and one codegen unit, at source commit
`d28256bd9ffb4ec115123bf95db69de6f6b2b3ed`. The report adds no implementation changes.

```sh
cargo +1.97.1 bench -p lean-shake --bench shake --no-run
cargo +1.97.1 bench -p lean-crypto --features ml-dsa,slh-dsa --bench dsa --no-run
cargo +1.97.1 bench -p lean-crypto --features ml-dsa,slh-dsa,shared-shake --bench dsa --no-run
```

The prepared DSA executables ran directly with `--quick`. The baseline metadata
reporter invokes `rustc` at runtime and reports the default nightly compiler on
PATH. That raw banner is preserved; it does not identify the compiler used to
build the executable. Both builds explicitly used 1.97.1. The shared launch also
set `RUSTUP_TOOLCHAIN=1.97.1` for the metadata subprocess.

The [primitive results](shake.csv) retain seven-sample min/median/max timings.
Input chunks are 97 bytes and output chunks 113 bytes, with identical buffer
and loop overhead. Short cases use 10,000 iterations per sample, longer cases
1,000. The reference is `shake` 0.1.0 with zeroization enabled.

| XOF | Input / output bytes | Reference median ns | Shared median ns |
| --- | ---: | ---: | ---: |
| SHAKE128 | 32 / 64 | 1,083 | 1,064 |
| SHAKE128 | 136 / 272 | 1,982 | 2,191 |
| SHAKE128 | 4,096 / 4,096 | 41,036 | 43,819 |
| SHAKE256 | 32 / 64 | 1,104 | 879 |
| SHAKE256 | 136 / 272 | 2,822 | 2,942 |
| SHAKE256 | 4,096 / 4,096 | 48,499 | 49,639 |

[Default DSA results](dsa-default.csv) and [shared results](dsa-shared.csv)
retain all operations, unchanged reference-library rows, three-sample ranges
and allocation counts. The existing harness checks three fixed-entropy key and
signature fixtures outside timers. Allocation counts were zero.

Native medians in milliseconds, default to shared:

| Scheme | Key generation | Deterministic signing | Prepared verification |
| --- | ---: | ---: | ---: |
| ML-DSA-44 | 0.165 → 0.151 | 0.914 → 0.872 | 0.068 → 0.067 |
| ML-DSA-65 | 0.285 → 0.173 | 0.925 → 0.687 | 0.091 → 0.065 |
| SLH-DSA-SHAKE-128s | 128.600 → 104.205 | 941.761 → 724.909 | 1.596 → 1.321 |
| SLH-DSA-SHAKE-256s | 120.101 → 117.614 | 1,421.573 → 1,510.673 | 3.766 → 3.297 |
| SLH-DSA-SHAKE-256f | 7.018 → 6.701 | 142.067 → 157.208 | 8.184 → 6.536 |

Results are mixed. Hedged 128s signing increases from 810.050 to 1,018.373 ms;
hedged 256s increases from 1,219.495 to 1,400.131 ms. Unchanged reference rows
also vary substantially, so these samples do not isolate the backend's effect
from host timing variation or establish a speedup. Integration remains opt-in.

Absorber and reader each occupy 208 bytes. The permutation has 240 bytes of
guarded scratch arrays. These counts are not complete-operation peak stack.
`llvm-size` reports default DSA text/data/total 908,763/114,608/1,023,371 bytes,
and shared 919,515/123,008/1,042,523 bytes. File sizes are 1,025,024 and
1,044,480 bytes. These include the harness, standard library and reference
libraries, rather than library-only deployment size.

ARM64 runtime results, complete-operation peak stack and a separate accelerated
SHAKE backend are unmeasured. Existing matrix and short-node SIMD routes remain.

Binary SHA-256 identities:

| Executable | SHA-256 |
| --- | --- |
| Default DSA | `04BFE38DA3AC469E50920069C886E33274222F5AF8B8B38784A1542B9A1AE31F` |
| Shared DSA | `842752D5276393C63674128D934DA79701A0F27F77FABF75483D24DFD870F6BA` |
| SHAKE | `DA65FBAE911632B8205EB8DE2B11169ABD2D074DAEFB3F3DFADDC4EB519389AC` |

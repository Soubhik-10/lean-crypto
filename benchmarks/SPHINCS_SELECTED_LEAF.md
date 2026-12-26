# Selected WOTS+C leaf reuse investigation

Refs #115.

The production signer still builds the complete lower trees. Two approaches
to reusing the selected leaf saved repeated chain prefixes without showing a
consistent signing speedup. The original [patch](data/sphincs-selected-leaf.patch)
is archived with its differential test.

## 160-v1 follow-up at `c00620b`

The second candidate recovered the signed leaf with `recover_wots` and built
only its five sibling subtrees, covering the other 31 leaves. It kept the
counter search and top tree intact and added no secret buffer. The test
`selected_wots_leaf_matches_both_lower_trees` checks the recovered leaf, root,
path and final hash address at positions 0, 16 and 31 in both lower layers.
The candidate also matched the full pinned 6,772-byte signature on SSE2.

The two leaf columns give the range of mean time per leaf in µs over
those six cases, with 200 iterations per case. The other columns give the
unchanged `keccak_backend` benchmark's seven-input medians in µs. Each pair
shows baseline → candidate. SIMD runs used baseline, candidate, candidate,
baseline order. Scalar ran once per binary.

| Path | Derive leaf | Recover leaf | Cached signing | One-shot signing |
| --- | ---: | ---: | --- | --- |
| Scalar | 564–684 | 199–255 | 80537 → 75136 | 665932 → 644391 |
| SSE2 | 296–331 | 115–128 | 44525 → 43996, 41195 → 40524 | 348896 → 353462, 344797 → 355267 |
| AVX2 | 123–139 | 55–73 | 22836 → 22030, 21047 → 24611 | 156762 → 159503, 153259 → 157143 |

| Path | Benchmark `.text` (bytes) | `sign_prepared` frame allocation (bytes) |
| --- | ---: | ---: |
| Scalar | 128682 → 129242 | 8632 → 8648 |
| SSE2 | 151978 → 152458 | 10696 → 10728 |
| AVX2 | 152122 → 152570 | 12600 → 12600 |

These runs used Rust `6c709eb42` on x86-64 MSVC with default crate features,
`-C link-arg=/INCREMENTAL:NO` and `-C target-feature=+avx2` for AVX2 only.
Scalar used the same host ABI with the scalar randomizer search, WOTS and
FORS branches selected locally. The stack figures use unwind metadata and
exclude register pushes and callees. Peak stack usage remains unmeasured.

Recovery saved time in isolation. Both SIMD builds took longer for one-shot
signing in both pairs, and cached AVX2 times moved in opposite directions.
The scalar key generation control moved more than one-shot signing
(582393 → 551196 µs). These short runs do not establish an
end-to-end benefit, so only the differential test is retained.

## Original candidate

The baseline is `7d9b80581a46d3d6410dc742fe3beae623de4022`. Both baseline source
files were restored exactly before compiling the baseline binaries.

After signing a lower XMSS tree's selected WOTS+C key, the candidate completes
the emitted intermediates through the existing WOTS recovery routine. Tree
construction reuses the resulting public leaf and derives the remaining leaves
normally. Counter search, serialization and the cached top tree are unchanged.
The added buffers hold emitted signature data and values derivable from it;
the candidate introduces no additional seed-derived secret buffer.

For 160-v1, the 40 chains have 600 total steps and selected digits sum to 375.
Completing the emitted intermediates takes 225 steps instead of regenerating all
600. Across the two lower trees this avoids 750 repeated prefix steps, plus
the selected keys' repeated secret derivation. The shared 144-bit configuration
avoids 680 repeated prefix steps.

## Measurement

The unchanged `keccak_backend` benchmark ran three alternating baseline/candidate
pairs per backend. Every process uses the same seven seed/message pairs, prepares
and verifies a signature before its timed operations, and reports min/median/max
over those inputs. The raw process summaries, including unchanged key-generation
and verification controls, are in [the CSV](data/sphincs-selected-leaf.csv).
`order` records the execution order within each backend's pair.

The host was an AMD Ryzen 9 8940HX, using logical CPU 16 (affinity mask 65536)
and process priority AboveNormal. Other task agents paused compilation, testing
and benchmarking. The compiler was Rust 1.97.1 (`8bab26f4f`, LLVM 22.1.6).
The binaries used the MSVC x86-64 target. SSE2 used the default target features
and inherited `RUSTFLAGS='-C link-arg=/INCREMENTAL:NO'`. AVX2 replaced that value
with `RUSTFLAGS='-C target-feature=+avx2'`. Cargo's benchmark fingerprints confirm
those flags; each baseline/candidate pair used identical flags. Both used `v160`,
without `fast-keccak` or `asm-keccak`.

The following ranges are min/median/max of the three **process medians**, in
microseconds. The CSV also retains each process's original input range.
The paired delta is the median of `candidate / baseline - 1` for the three pairs.

| Backend | Operation | Baseline | Candidate | Paired delta |
| --- | --- | --- | --- | --- |
| SSE2 | One-shot signing | 300976 / 306589 / 317701 | 319134 / 322449 / 327542 | +4.09% |
| SSE2 | Cached signing | 36918 / 38446 / 39459 | 35451 / 39220 / 42090 | +2.01% |
| AVX2 | One-shot signing | 147066 / 149801 / 154620 | 141541 / 141995 / 152454 | -3.45% |
| AVX2 | Cached signing | 21719 / 22827 / 24992 | 21238 / 21302 / 21502 | -5.80% |

The candidate's AVX2 signing medians were lower in all three pairs; SSE2 one-shot
medians were higher in all three. However, unchanged control operations also
varied substantially: AVX2 verification in pair 2 changed from 520 to 244 us,
and key-generation process medians ranged from 119706 to 131293 us on AVX2 and
240576 to 282259 us on SSE2. These observations do not isolate the candidate's
small expected effect. No cause for that variability was measured.

## Code and stack size

The `.text` virtual sizes below describe the whole benchmark executable. Stack
allocation comes from the `sign_prepared` function's unwind metadata; each also
pushes eight 64-bit nonvolatile registers. This is **not** peak signing stack
usage, because callees and recursive tree construction are excluded.

| Backend | Baseline `.text` | Candidate `.text` | Baseline stack allocation | Candidate stack allocation |
| --- | --- | --- | --- | --- |
| SSE2 | 154171 B | 154427 B | 10648 B | 10648 B |
| AVX2 | 155339 B | 155467 B | 12664 B | 12600 B |

Whole executable sizes were unchanged at 199168 B for SSE2 and 200704 B for AVX2.
Scalar latency/code size and total peak stack usage were not measured.

## Correctness and reproduction

With the candidate applied, Rust 1.97.1 release suites passed 26 functional tests
on SSE2 and 28 on AVX2. Two existing formal export tests were ignored in each
configuration. The combined differential test covers first, middle and last
selected leaves in both lower trees for both parameter sets. It compares recovered
leaves with independent secret-chain derivation, roots and authentication paths
with the existing tree builder, and the final observable hash address.

Existing suites also check complete pinned 144-bit and 6772-byte 160-v1 signatures,
reference interoperability, cache reuse, allocation behavior, and counter and
randomizer ordering/budgets. Eight focused tree/signing/160-v1 tests also passed
with `v160`, `fast-keccak` and `asm-keccak` enabled together. Formatting and
all-target Clippy passed with both `v160` and all features. Source-refinement
proofs were not rerun and do not certify this candidate.

Apply the patch at the baseline revision in an existing checkout:

```sh
git apply --check benchmarks/data/sphincs-selected-leaf.patch
git apply benchmarks/data/sphincs-selected-leaf.patch
RUSTFLAGS='-C link-arg=/INCREMENTAL:NO' cargo +1.97.1 test --release --locked -p lean-sphincs --features v160
RUSTFLAGS='-C link-arg=/INCREMENTAL:NO' cargo +1.97.1 bench --locked -p lean-sphincs --features v160 --bench keccak_backend
RUSTFLAGS='-C target-feature=+avx2' cargo +1.97.1 test --release --locked -p lean-sphincs --features v160
RUSTFLAGS='-C target-feature=+avx2' cargo +1.97.1 bench --locked -p lean-sphincs --features v160 --bench keccak_backend
git apply -R benchmarks/data/sphincs-selected-leaf.patch
```

Build baseline and candidate into separate target directories and preserve their
binaries before alternating execution. Use the same affinity, priority, toolchain
and backend flags for both. The benchmark already contains its warmup and
signature-equality checks. Scalar execution, stable repeated measurements and
total peak-stack measurements remain necessary before enabling reuse by default.

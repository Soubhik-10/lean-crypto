# SLH-DSA WOTS+ batching

On x86-64, signing and public root generation use the shared SIMD
Keccak-f[1600] permutation to hash two or four independent chains at
once. Each chain step takes its input from the previous step of that chain. Each SHAKE256
state uses `PK.seed || ADRS || value`, the `0x1f` suffix, the final rate
bit and a complete 32-byte address. Endpoints are absorbed in chain order.
The remaining chain or chains use the scalar path (one with SSE2 and three
with AVX2).
The batch clears its chain buffers, extracted words and packed state.
Other targets use scalar hashing. See [verification measurements](SLH_VERIFY.md)
for the separate recovery path.

## Signing on the integrated path

Median milliseconds for seven alternating pairs of uncached signatures on
one Ryzen 9 8940HX core, Rust 1.97.1 release, based on `ca8a43b`. Each pair
uses the same key, message and context. Compare columns within each build.

| Target | Parameter | Scalar | Batched | Time saved |
| --- | --- | ---: | ---: | ---: |
| x86-64 | SHAKE-128s | 1307.408 | 766.036 | 41.4% |
| x86-64 | SHAKE-256s | 2008.391 | 1400.544 | 30.3% |
| x86-64 | SHAKE-256f | 212.087 | 131.389 | 38.0% |
| x86-64-v3 | SHAKE-128s | 1161.495 | 732.828 | 36.9% |
| x86-64-v3 | SHAKE-256s | 1729.891 | 1061.833 | 38.6% |
| x86-64-v3 | SHAKE-256f | 188.167 | 94.182 | 49.9% |

## Original experiment

The recorded results use the original experiment based on main revision
`2c9f3e8`. The probe exercises uncached signing and selects that path
explicitly on newer revisions.

Intel Core i5-1340P, Windows x86-64, Rust 1.97.1 release. The default target
uses two lanes with SSE2. A separate build with `-C target-feature=+avx2`
uses four lanes. Each signing comparison alternates scalar and batched
order for seven identical per-pair 64-byte inputs. Times are median
milliseconds, with the observed minimum and maximum in brackets. Public
root timing isolates repeated WOTS+ leaves and their XMSS reduction. The
WOTS+ profile times leaf calls during one separate scalar signature and
includes the profiling overhead.

| Build | Parameter | Scalar signing, ms | Batched signing, ms | Median change | Scalar public root, ms | Batched public root, ms | Scalar WOTS+ share |
| --- | --- | ---: | ---: | ---: | ---: | ---: | ---: |
| SSE2 | SHAKE-128s | 638.018 [619.151–692.400] | 446.159 [427.542–534.445] | −30.1% | 84.436 [81.018–97.079] | 56.079 [54.010–61.305] | 91.7% |
| SSE2 | SHAKE-256s | 1039.855 [946.270–1110.859] | 778.783 [731.586–808.270] | −25.1% | 85.010 [79.069–86.416] | 56.484 [52.375–56.820] | 67.8% |
| SSE2 | SHAKE-256f | 106.691 [103.748–111.107] | 77.634 [75.999–83.156] | −27.2% | 5.199 [4.968–5.774] | 3.590 [3.335–3.990] | 84.2% |
| AVX2 | SHAKE-128s | 730.272 [630.332–791.695] | 492.331 [435.912–534.225] | −32.6% | 96.145 [80.051–105.461] | 51.658 [43.147–54.871] | 92.0% |
| AVX2 | SHAKE-256s | 978.373 [942.536–1570.928] | 645.139 [628.861–915.428] | −34.1% | 80.882 [78.970–91.478] | 48.748 [46.352–55.279] | 66.8% |
| AVX2 | SHAKE-256f | 106.943 [103.408–109.997] | 62.344 [61.596–75.866] | −41.7% | 5.248 [5.046–5.943] | 3.133 [3.031–4.347] | 83.0% |

Each row compares modes within one binary. The two binaries ran separately,
so their absolute times include different host conditions. Verification used
the scalar recovery function in this experiment. Scratch includes 400/800
bytes of packed state, 32–64/64–128 bytes of chain storage and up to 16/32
bytes of extracted lane words for SSE2/AVX2, respectively. These sizes omit
other frames, compiler spills, and public addressing data.

The release test executable's PDB and PE unwind records give function body
size and fixed frame allocation for the prototype symbols below. Each
cell is code bytes / fixed frame bytes, including callee-saved pushes.
The permutation is shared by both seed widths within each binary.

| Build | Batch leaf, N=16 | Batch leaf, N=32 | Pack and extract, N=16 | Pack and extract, N=32 | SIMD permutation |
| --- | ---: | ---: | ---: | ---: | ---: |
| SSE2 | 2,331 / 1,032 | 2,763 / 1,016 | 977 / 456 | 1,080 / 456 | 5,899 / 584 |
| AVX2 | 3,670 / 1,112 | 3,321 / 1,080 | 628 / 888 | 772 / 888 | 4,947 / 1,064 |

The five bodies total 13,050 bytes in the SSE2 test executable and 13,338
bytes in the AVX2 executable. The frames describe individual functions in
those executables. End-to-end peak stack, incremental shipping code size,
and runtime feature dispatch were outside that measurement.


Run the agreement tests and benchmark on an x86-64 host. Add the AVX2 setting
only when supported by the CPU and OS.

```sh
cargo +1.97.1 test --release --locked -p lean-slh-dsa --lib
cargo +1.97.1 test --release --locked -p lean-slh-dsa --lib -- --ignored --nocapture --test-threads=1
RUSTFLAGS="-C target-feature=+avx2" cargo +1.97.1 test --release --locked -p lean-slh-dsa --lib
RUSTFLAGS="-C target-feature=+avx2" cargo +1.97.1 test --release --locked -p lean-slh-dsa --lib -- --ignored --nocapture --test-threads=1
```

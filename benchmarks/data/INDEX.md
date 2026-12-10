# Retained benchmark evidence

Files are preserved byte for byte from their published versions. Each dataset
records its own source revisions, build details and sampling boundaries.

| Dataset | Evidence |
| --- | --- |
| [Current full beta.3 suite](sphincs-beta3-full-1619000-2026-12-10.json), [CSV summary](sphincs-beta3-full-1619000-2026-12-10-summary.csv) | Production source `1619000`; 93 cases × four configurations × 44 samples × two passes = 32,736 retained batches. Direct/wire APIs, three individual fixtures, mixed 11-input corpus, rejection paths, hash kernels and recovery. First two passes selected uniformly on request; all third-pass results excluded |
| [Earlier beta.3 alignment experiment](sphincs-avx2-alignment-2026-12-10.json) | Saved baseline versus aligned contexts; nine fresh process pairs per hashing backend, all 1,728 sample batches, control-normalized changes and binary hashes; SSE2 binaries unchanged |
| [Earlier targeted beta.3 suite](sphincs-beta3-2026-12-10.json) | Before alignment; SSE2/AVX2 × RustCrypto/assembly; all 12,672 sample batches, 11 shared fixtures, exact pins and build metadata |
| [Historical native APIs](native-2026-11-23.json) | Older signature/recovery campaign; all 132 samples per operation and exact setup |
| [Historical aggregate verifier](verifier-2026-11-23.json) | Older proof format; CPU-pinned default/assembly runs, all paired samples and source/build/proof fingerprints; not new beta.3 results |
| [Native API confirmation](ecrecover-2026-11-18.json) | Rust API/recovery campaigns and their original controls |
| [Recovery backends](ecrecover-backend-audit-2026-11-18.json) | C compiler controls, k256 and 32 ECDSA fixtures |
| [leanVM versus evm2](leanvm-ecrecover-2026-11-18.json) | Six fresh processes and every retained sample |
| [Batching audit](optimization-audit-2026-11-18.json) | Ablations, backend swaps, all hash preimages and assembly evidence |
| [Go confirmation](go-bench-2026-11-18.json) | PR-pinned cgo/non-cgo runs; [separate report](../go-bench-res.md) |

[Historical datasets](../archive/data/) accompany the [archived reports](../archive/README.md).
The current report uses only the full beta.3 suite. Earlier datasets are not
pooled with it. Aggregation and proving measurements remain historical; the
10 December 2026 campaign covers standalone leanSPHINCS only.
Fresh generated reports belong in ignored `benchmarks/results/`; build caches
belong in ignored `benchmarks/build/` or Cargo target directories.

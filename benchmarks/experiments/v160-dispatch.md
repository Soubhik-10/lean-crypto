# Matching 160-v1 SHAKE and Keccak probes

Refs #238. The [measurements](v160-dispatch.csv) compare the default
`sha3` reader with `shared-shake` while holding `fast-keccak` enabled.
Both selected the **same SSE2 fallback** during timing and native stack
measurement. The Intel Core i5-1340P supports AVX2 but lacks AVX-512F
and AVX-512VL. No accelerated AVX-512VL stack result is available here.

The [short-node dispatcher](../../crates/sphincs/src/hash/fast_batch.rs)
processes four logical lanes in two SSE2 pairs on this build. Message
digest batches use two SSE2 lanes directly. Neither route uses the SHAKE
reader. SHAKE256 supplies secret streams and upper-tree siblings during
key derivation and signing. Verification does not derive secrets and
serves as a control.

The observed cached-signing peak was 19,008 bytes with the default reader
and 16,768 with the shared reader. Verification reached 6,000 bytes in
both. All timing ranges overlap. These observations provide no clear
latency preference on this shared host.

## Reproduce

Use the experiment files with source revision
`e284a296d4c1b9208c607b23230f72225061959b`. From the workspace root
on Windows x64 run

```powershell
python benchmarks/experiments/v160-dispatch.py build
python benchmarks/experiments/v160-dispatch.py run
```

The [runner](v160-dispatch.py) checks Cargo's active features, reuses
the [signing stack callback](../evm2/dsa/signing_stack.rs) and writes
`target/hash238/matched.csv`. The [probe](v160-dispatch.rs) uses the
same dispatch predicate as the library. The runner rejects a changed
dispatch banner between builds or a changed operation set.

- Windows 11 build 26300, logical CPU 2. Other builds ran on the host.
  Cargo 1.97.1, locked dependencies, rustc 1.100.0-nightly
  (`f7575a9da`, LLVM 23.1.1) for both modes, `x86_64-pc-windows-msvc`,
  opt-level 3, one codegen unit, `+sse2`, no assembly or cross-crate LTO.
- Each operation runs once for validation, then once for measurement.
  The [public fixture](../../crates/sphincs/tests/common/mod.rs) supplies
  the expected key, message and all 6,772 signature bytes. The separate
  timing executable uses `Instant` and checks results outside the timer.
  The CSV reports minimum, median and maximum nanoseconds across eight
  fresh processes per reader, alternating which reader runs first.
- The stack pass adds `-Zinstrument-mcount` to the libraries only.
  `peak_bytes` measures the deepest callback below the caller's starting
  position over one complete operation. It includes nested instrumented
  calls. It excludes the outer driver frame and may miss uninstrumented
  runtime calls. These observations do not bound production stack usage.
- Caller-owned storage includes a 32-byte seed, 40-byte message, 40-byte
  public key, 6,772-byte signature and a 41,208-byte key for cached signing.
  Executable file sizes include the driver. They do not isolate library
  text, and no static frame size is used as a peak.

The [Linux comparison](../../crates/keccak/benchmarks/compare.sh) still
reports a separate Massif **process** peak including startup. It now
labels a backend mismatch with both actual banners. Even a matched
Massif result includes the harness. This experiment leaves ARM64,
native AVX-512VL, SHA-2 and the remaining signature profiles open.

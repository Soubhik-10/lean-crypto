# Hosted Linux Keccak comparison

The [ARM64](https://github.com/Soubhik-10/lean-crypto/actions/runs/51803303185/job/160151287721)
and [x86-64](https://github.com/Soubhik-10/lean-crypto/actions/runs/51803303185/job/160151288005)
jobs ran the [driver](compare.sh) at `d4eaeb210f14ec88d2494e27e9e65b491f7f4b05`
on 2026-12-25. Both used Ubuntu 24.04, Linux 7.0.0-1020-azure, Rust 1.97.1
(`8bab26f4f`), the locked Cargo bench profile, unset `RUSTFLAGS` and
Valgrind 3.22.0. These are elapsed times on shared hosts. Small differences
within a run can reflect runner noise. Each machine ran default first.

## Short inputs

The [timing samples](linux-short.csv) report min, median and max nanoseconds
per message across seven samples of 10,000 calls. Each batch used four distinct
messages. Rows separate 20-byte nodes from 32-byte digests. The 160-v1 inputs
were 62, 66, 82, 112 and 120 bytes. The additional lengths were 58, 76, 128 and
132 bytes, including 144-bit workloads. The shared 62-byte length appears once
per implementation and output size. These are primitive timings only.

On Neoverse-N2, the 62-byte Alloy full-digest median increased from 516 to
740 ns with assembly. The direct assembly candidate measured 255 ns and
the separate scalar candidate measured 260 ns in the assembly build.
On AMD EPYC 9V74 the Alloy median fell from 365 to 278 ns. The dispatched
four-lane digest measured 52 ns per message in both builds. Direct assembly
reported `keccak1600-armv8` and `keccak1600-x86_64`, respectively.

## 160-v1 operations

The [operation results](linux-v160.csv) include ranges over seven distinct
seed and message pairs with 100 verifications per pair. Values below are
medians in microseconds. The harness checks signature agreement outside
timing. The x86 batch mode is unavailable on ARM64.

| Host | Assembly | Batch | Key generation | Signing | Cached signing | Verification |
| --- | --- | --- | ---: | ---: | ---: | ---: |
| ARM64 | Off | Scalar | 326384 | 371699 | 44185 | 473 |
| ARM64 | On | Scalar | 466060 | 528290 | 62173 | 683 |
| x86-64 | Off | SSE2 | 128811 | 146406 | 18013 | 200 |
| x86-64 | On | SSE2 | 128193 | 145696 | 17870 | 193 |
| x86-64 | Off | AVX-512VL | 43345 | 50799 | 7575 | 87 |
| x86-64 | On | AVX-512VL | 42639 | 49821 | 7372 | 79 |

Assembly regressed all four ARM64 operations on this host. Both x86-64
builds saw lower medians with `fast-keccak` enabled. Keep the accelerated
backend opt-in. These measurements do not predict other CPUs or builds.

## Executable and stack observations

The stack column is the maximum `mem_stacks_B` recorded by Massif during
a separate fixture run, including process startup, harness and library
calls. Instrumentation selected SSE2 even when native x86 timing selected
AVX-512VL. The stack column cannot establish an AVX-512VL stack requirement
or an upper bound for production. Binary size includes the linked driver.

| Host | Benchmark | Features | Native batch | Massif batch | File bytes | Peak stack bytes |
| --- | --- | --- | --- | --- | ---: | ---: |
| arm64 | short_inputs | default | n/a | n/a | 535152 | 7824 |
| arm64 | keccak_backend | v160 | scalar | scalar | 539288 | 148848 |
| arm64 | short_inputs | asm | n/a | n/a | 599312 | 7824 |
| arm64 | keccak_backend | v160+asm-keccak | scalar | scalar | 537016 | 147904 |
| x86_64 | short_inputs | default | AVX-512VL | SSE2 | 755608 | 7680 |
| x86_64 | keccak_backend | v160 | SSE2 | SSE2 | 514056 | 155024 |
| x86_64 | keccak_backend | v160+fast-keccak | AVX-512VL | SSE2 | 531152 | 156096 |
| x86_64 | short_inputs | asm | AVX-512VL | SSE2 | 778408 | 7680 |
| x86_64 | keccak_backend | v160+asm-keccak | SSE2 | SSE2 | 513288 | 154848 |
| x86_64 | keccak_backend | v160+asm-keccak+fast-keccak | AVX-512VL | SSE2 | 529072 | 155904 |

<details>
<summary>CPU flags reported by the runners</summary>

```text
arm64 fp asimd evtstrm aes pmull sha1 sha2 crc32 atomics fphp asimdhp cpuid asimdrdm jscvt fcma lrcpc dcpop sha3 sm3 sm4 asimddp sha512 sve asimdfhm uscat ilrcpc flagm sb paca pacg dcpodp sve2 sveaes svebitperm svesha3 svesm4 flagm2 frint svei8mm svebf16 i8mm bf16
x86_64 fpu vme de pse tsc msr pae mce cx8 apic sep mtrr pge mca cmov pat pse36 clflush mmx fxsr sse sse2 ht syscall nx mmxext fxsr_opt pdpe1gb rdtscp lm constant_tsc rep_good nopl xtopology tsc_reliable nonstop_tsc cpuid extd_apicid aperfmperf tsc_known_freq pni pclmulqdq ssse3 fma cx16 pcid sse4_1 sse4_2 movbe popcnt aes xsave avx f16c rdrand hypervisor lahf_lm cmp_legacy svm cr8_legacy abm sse4a misalignsse 3dnowprefetch osvw topoext vmmcall fsgsbase bmi1 avx2 smep bmi2 erms invpcid avx512f avx512dq rdseed adx smap avx512ifma clflushopt clwb avx512cd sha_ni avx512bw avx512vl xsaveopt xsavec xgetbv1 xsaves user_shstk avx512_bf16 clzero xsaveerptr rdpru arat npt nrip_save tsc_scale vmcb_clean flushbyasid decodeassists pausefilter pfthreshold v_vmsave_vmload avx512vbmi umip avx512_vbmi2 gfni vaes vpclmulqdq avx512_vnni avx512_bitalg avx512_vpopcntdq rdpid fsrm
```

</details>

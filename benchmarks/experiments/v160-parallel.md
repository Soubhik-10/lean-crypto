# 160-v1 cache construction and parallel FORS

Refs #269. Keep both schedules experimental. Four workers cut median cache
construction from 135.40 to 51.37 ms on this host, but the caller alone used
126,656 bytes of observed stack during setup. Parallel FORS also helped at
two and four workers, with no consistent gain at one. Before adopting either
schedule, address the construction stack cost where applicable and extend
the cache, FORS and parallel proofs. The [patch](v160-parallel.patch) is
only for the benchmark. It makes no change to the shipped API.

## Cache setup

The caller provides the pool. Split the 1,024 leaves into contiguous disjoint
halves until each task has one worker's share. Each branch has its own address
state. After the join, the original serial loop hashes parents in order,
then derives the ten upper siblings from the original reader.

All timings are milliseconds, median (minimum–maximum) over seven fixtures.
The last two columns hold signing constant at **stock serial** to isolate
construction. Each total adds that fixture's cache time to its first signature
or its four signatures before computing statistics. These are sums of timed
calls, excluding intervening checks and pool creation.

| Workers | Pool ready | Cache | Cache + 1 serial | Cache + 4 serial |
| ---: | ---: | ---: | ---: | ---: |
| Serial | — | 135.40 (127.77–150.46) | 153.92 (144.80–169.20) | 209.81 (201.63–227.30) |
| 1 | 0.067 (0.051–0.115) | 135.65 (125.24–137.36) | 153.52 (142.27–156.61) | 208.52 (199.10–213.39) |
| 2 | 0.085 (0.070–0.127) | 73.52 (67.93–81.02) | 92.46 (84.96–99.76) | 149.12 (141.79–157.85) |
| 4 | 0.126 (0.104–0.174) | 51.37 (41.04–66.90) | 70.73 (58.72–84.09) | 127.44 (115.55–138.74) |

For comparison, stock `key_gen` took 132.71 (127.02–158.22) and one-shot
`sign` took 156.85 (144.81–178.90). The cached constructor above is
`SigningKey::from_seed` for serial and the isolated `from_pool` for workers.
Pool ready measures construction and a broadcast to all workers, excluding
teardown. The signing runs reuse separate prebuilt pools.

## FORS within a complete warm signature

Both variants use the same parallel lower XMSS calls. In `xmss`, FORS runs
serially. In `xmss_fors`, split the 17 openings and roots at lane-group
boundaries. Schedule eight two-tree batches and the scalar tail in the same
pool. Each batch runs the original reader loop at the original tree bases,
writing to disjoint 220-byte records. Tree 16 uses the extracted serial
builder. Join before compressing all roots in tree order.

Warm is the per-fixture mean of four complete signatures, including scheduling,
randomizer and WOTS searches and serialization. Stock serial warm took
18.90 (17.96–19.21) ms. Totals use the matched pooled cache time above.

| Workers | Schedule | Warm | Cache + 1 | Cache + 4 |
| ---: | --- | ---: | ---: | ---: |
| 1 | xmss | 18.39 (17.04–20.92) | 153.66 (141.80–158.40) | 210.23 (193.41–220.00) |
| 1 | xmss_fors | 18.67 (17.70–20.76) | 154.84 (142.65–156.54) | 211.94 (196.02–215.07) |
| 2 | xmss | 14.92 (14.11–15.60) | 88.82 (81.84–96.18) | 132.71 (124.36–143.41) |
| 2 | xmss_fors | 11.29 (10.49–11.56) | 85.01 (78.18–91.59) | 118.66 (109.87–126.00) |
| 4 | xmss | 13.60 (13.31–21.35) | 65.37 (53.62–83.41) | 107.08 (94.92–145.04) |
| 4 | xmss_fors | 8.35 (7.57–10.35) | 60.33 (47.78–76.47) | 83.04 (71.31–102.97) |

Parallel FORS reduced warm time in all seven paired fixtures at both two
and four workers. The median paired reductions were 3.72 and 5.73 ms.
It won only twice at one worker. [Raw timings](v160-parallel.csv) are in
nanoseconds. Workers 0 denotes serial. The index is the message within
a fixture for warm rows.

## Storage and checks

The inline public tree is 41,160 bytes. The key occupies 41,208 bytes including
the public key and borrowed seed pointer. Each address occupies 82 bytes,
a reader 336 and the ordered FORS root array 340. The caller supplies the
32-byte seed and 40-byte message and receives a 6,772-byte signature.

[Instrumented measurements](v160-parallel-stack.csv) give bytes for fixture
zero, including whole calls through the hash routines. Columns show the
largest observed caller depth, individual worker depth and sum of depths
in a single call. The CSV includes every worker separately.

| Operation | Workers | Caller | Largest worker | Largest sum |
| --- | ---: | ---: | ---: | ---: |
| keygen | 0 | 9,040 | — | 9,040 |
| one_shot | 0 | 86,448 | — | 86,448 |
| cache | 0 | 45,600 | — | 45,600 |
| cache | 1 | 126,656 | 3,936 | 130,592 |
| cache | 2 | 126,656 | 4,720 | 135,376 |
| cache | 4 | 126,656 | 5,344 | 144,688 |
| serial | 0 | 18,800 | — | 18,800 |
| xmss | 1 | 18,768 | 8,544 | 27,312 |
| xmss_fors | 1 | 12,256 | 12,800 | 25,056 |
| xmss | 2 | 18,768 | 8,624 | 34,832 |
| xmss_fors | 2 | 12,256 | 12,000 | 32,880 |
| xmss | 4 | 18,768 | 8,544 | 47,280 |
| xmss_fors | 4 | 12,256 | 13,568 | 46,912 |

The separate `-Zinstrument-mcount` build records the lowest callback stack
address per thread during each operation relative to the caller before the
call or worker before entering Rayon. Worker depths include pool execution.
The sum estimates aggregate scratch. Thread peaks can occur at different
times. The outer driver frame, preexisting pool storage, reserved stacks
and uninstrumented runtime frames are outside this estimate. Compiler and
scheduling differences affect the observations, so these are not stack
bounds. The benchmark allocator counted zero allocations or reallocations
during the measured calls, excluding pool setup.

The [probe](v160-parallel.rs) compares every 20-node path for all 1,024
leaves to serial construction, checks public keys and compares all 6,772
signature bytes against stock signing. Both verifiers accept the timed
fixtures and reject a changed first FORS opening in the known-answer case.
Validation also covers stock parallel signing. For error handling the
experiment forces the randomizer or selected WOTS attempt budgets to zero.
With multiple budgets empty, serial and pooled paths report randomizer
exhaustion first, then the earliest affected layer (0, 1 or 2). This
exercises the error paths without iterating through 2³² candidates. Timed
calls keep the normal limits. All tasks join before return, readers stay
local to their original tree builders, and the cached key retains only
public data and the borrowed seed pointer. The caller still counts every
request, including repeats and failures, toward 130,687 per seed.

## Reproduce

From the workspace root at `e284a296d4c1b9208c607b23230f72225061959b`
with these experiment files on Windows x64, run

```powershell
python benchmarks/experiments/v160-parallel.py build
python benchmarks/experiments/v160-parallel.py run
```

The [runner](v160-parallel.py) applies the patch only to a temporary source
copy. Build runs validation and writes `target/v160-269/peaks.csv`. Run
writes `target/v160-269/timing.csv`. Cargo 1.97.1 builds locked release
dependencies with `v160-parallel`. The host target is
`x86_64-pc-windows-msvc`, opt-level 3, one codegen unit, SSE2 and no
cross-crate LTO. Timing used rustc 1.97.1 (`8bab26f4f`), stack probing
1.100.0-nightly (`f7575a9da`). Dispatch is two-lane `wide::u64x2`
Keccak for batches, scalar Keccak for the tail and `sha3` 0.11.0 SHAKE256
readers. No fast-keccak, asm-keccak or shared-shake feature was enabled.

Fixture i uses repeated seed byte 0x42 + i and message bytes 0x23 + i + j
for j = 0 through 3. Construction order rotates and FORS order alternates.
The timing process and its children used logical CPUs 0, 2, 4 and 6 on an
Intel Core i5-1340P running Windows 11 build 26300. Concurrent builds on the
shared host could affect wall time. Other processor layouts, dispatch paths,
LTO settings and sustained throughput under load remain unmeasured.

# Historical batching inside beta.3 verification

The retired standalone beta.3 profile has 16 FORS trees of height 10 and 36 base-16
WOTS+C chains per hypertree layer, with target sum 340. Nodes have 18 bytes;
public keys and messages have 36 bytes, and signatures have 5,646 bytes.
The measurements below use the source and reference revisions recorded in the
[beta.3 benchmark report](README.md). They do not describe the current 160-v1
profile, which has 17 FORS trees, 40 chains and 20-byte nodes.

## Scheduling independent hashes

One `verify` call authenticates one signature. Independent FORS authentication
paths advance together; WOTS recovery buffers the 36 chains and carries
pending steps between groups. SSE2 processes two independent Keccak states
per vector group, and AVX2 processes four. Dependent steps within a chain,
path or hypertree remain ordered. Scalar tails handle partially filled groups.

Each SIMD word holds the same 64-bit lane from independent Keccak states.
Vector instructions apply the same permutation step to those states. Batching
preserves signature order and all domain/address inputs. A valid verification
still performs 812 Keccak calls and 829 logical permutations.

The private hash context is aligned to 64 bytes on AVX2. It occupies 128 bytes
instead of 76; four contexts therefore use 512 rather than 304 bytes. This
adds 208 bytes of stack storage without heap allocation. Other targets retain
their existing context layout.

## Evidence and limits

The [full beta.3 benchmark report](README.md) compares the production library
with the same pinned reference in all four SSE2/AVX2 × RustCrypto/assembly
configurations. Those timings include all implementation differences; they
do not isolate the contribution of batching or alignment. The earlier paired
alignment experiment remains in the [data index](data/INDEX.md).

The retired standalone profile and its source certificates have been removed.
Current [160-v1 proof coverage](../formal/V160/README.md) is partial and does
not establish hardware timing, constant-time behavior or compiler output.

More live states, packing and scalar tails can increase register or stack
pressure. Results depend on compiler and CPU. ARM uses the selected Alloy
hashing backend without the x86 batching path. Native verification performance
does not establish aggregation or proving performance.

The [older batching audit dataset](data/optimization-audit-2026-11-18.json)
retains its original ablations, hash traces and source/build evidence. It used
the retired parameter set and was not rerun for beta.3. Its scores are excluded
from the beta.3 report.

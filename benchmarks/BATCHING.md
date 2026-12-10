# Batching inside beta.3 verification

The current leanSPHINCS profile has 16 FORS trees of height 10 and 36 base-16
WOTS+C chains per hypertree layer, with target sum 340. Nodes have 18 bytes;
public keys and messages have 36 bytes, and signatures have 5,646 bytes.
The exact [scheme and release pins](../formal/upstream.json) are shared by
the implementation, conformance tests and benchmark reference.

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

The [current source certificate](../formal/Current/README.md) covers scalar
and SIMD functional behavior under its translation and library models. It
does not prove hardware timing, constant-time behavior or compiler output.

More live states, packing and scalar tails can increase register or stack
pressure. Results depend on compiler and CPU. ARM uses the selected Alloy
hashing backend without the x86 batching path. Native verification performance
does not establish aggregation or proving performance.

The [older batching audit dataset](data/optimization-audit-2026-11-18.json)
retains its original ablations, hash traces and source/build evidence. It used
the retired parameter set and was not rerun for beta.3. Its scores are excluded
from the current report.

# lean-shake

Allocation-free `no_std` SHAKE128 and SHAKE256 with FIPS 202's `0x1f` suffix
and 168-byte and 136-byte rates. Absorbers and readers can be cloned; readers
retain their position across repeated reads. Owned state, cursors and scalar
permutation scratch are cleared on drop. Debug output omits state contents.

The safe scalar permutation adapts the in-house `Keccak-f[1600]` schedule to
guarded scratch arrays. Ethereum Keccak-256 keeps its separate `0x01` suffix.
There is no accelerated SHAKE dispatcher in this crate.

Enable `shared-shake` on `lean-ml-dsa`, `lean-slh-dsa`, `lean-sphincs`, or the
`lean-crypto` facade to select this backend. Defaults retain the existing XOFs.
ML-DSA's specialized public matrix SIMD expansion and SLH-DSA's short-node
batch kernels remain in use on supported build targets, with their existing
feature checks and framing. leanSPHINCS uses the shared reader for secret
expansion. See the [SHAKE contracts](../../formal/LeanCrypto/README.md#shake-streams)
for the scalar stream proof and its trusted loop summaries. Existing signature
proofs remain scoped to the default implementation.

```sh
cargo test -p lean-shake --test shake
cargo bench -p lean-shake --bench shake
cargo bench -p lean-crypto --bench dsa --features ml-dsa,slh-dsa,shared-shake -- --quick
```

The primitive benchmark compares short and streaming inputs with the existing
`shake` backend. Both consume identical chunks and output lengths. The complete
signature benchmark checks fixed-entropy agreement before timing key generation,
signing and verification. Run default and `shared-shake` builds with identical
compiler and target settings on an idle host.

For each rate, compare the 74-byte input and 800-byte output rows. They
squeeze the same stream with different read sizes. The 16- and 24-byte rows
keep cursors word-aligned. A 20-byte read alternates alignment, while 40 bytes
covers two nodes in one call. The rate-sized and single-read rows give controls
for crossing a block boundary and for call overhead. The 4,096-byte rows
check whether a difference persists on longer streams. Timings include
absorption and finalization.

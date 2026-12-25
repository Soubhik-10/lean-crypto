# Native DSA proofs

Run `python3 scripts/check_dsa.py` with the pinned Rust and Lean toolchains.
Files under [required/](required/) register the parameter sets whose
native theorems must be audited. The family source manifests pin the reviewed
production inputs. The checker compiles the selected families with the locked
release profile, validates selected MIR bodies, and generates Lean definitions
for the matched operations and parameter initializers. The MIR checker is a
trusted, deliberately small reader for Rust 1.97.1.

The existing adapter proofs still use abstract signing and verification
operations. Native theorems below that boundary establish specific arithmetic,
encoding, and tree properties. The proof scope for each family is documented
with its native modules. SHAKE, full Rust-to-Lean equivalence, cryptographic
security, timing, and zeroization are outside these results.

The specifications use [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final)
and [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final).

## SHAKE SLH-DSA

The scheduled DSA job imports each named `source` theorem below alongside
`parameters` and `core`. Each row uses its own dispatch, key sizes, signature
layout and digest split. All widths are bytes except the tree index.

| Native namespace | Wrapper SK / PK / signature | Native digest FORS / tree / leaf | Tree bits | Primitive contract |
| --- | ---: | ---: | ---: | --- |
| [SlhDsaShake128s](SlhDsaShake128s.lean) | 64 / 32 / 7,856 | 21 / 7 / 2 | 54 | SHAKE256, 16-byte nodes |
| [SlhDsaShake256s](SlhDsaShake256s.lean) | 128 / 64 / 29,792 | 39 / 7 / 1 | 56 | SHAKE256, 32-byte nodes |
| [SlhDsaShake256f](SlhDsaShake256f.lean) | 128 / 64 / 49,856 | 40 / 8 / 1 | 64 | SHAKE256, 32-byte nodes |

The [trusted checker](../../../scripts/dsa_slh_wrapper.py) matches the
wrapper method bodies and argument order in the pinned Rust sources.
It checks the expanded release MIR calls and promoted parameter tables,
extracts the RNG context guard, widths and address domains and emits
`RustSlhApi`. Three controls bypass the hashes and require rejection of a
swapped message and context, a shifted address field and reversed siblings.

* [SlhWrapper](../SlhWrapper.lean) relates those normal-return operations
  to the family model. It covers the three key-generation draws, byte
  imports and exports, redacted signing-key formatting, both signing modes,
  draw width and failure, context and output limits and the raw verdict.
  Exact-size imports preserve arbitrary bytes. Successful signatures verify
  under a generated or consistent secret key.
* [SlhWire](SlhWire.lean) accounts for the complete signature, including
  authentication paths. [SlhEngine](SlhEngine.lean) instantiates the
  [native tree proofs](Slh.lean) with addressed hashes, models both message
  hashes and discharges the family model's backend correctness premise.
  Verification uses public data only. The 256f theorem `all_tree_bits`
  proves equality to the full big-endian tree word.

The proof treats SHAKE as a deterministic function on concatenated byte
slices with the requested output width. Rust slice and array operations,
standard Result and formatting behavior, RNG calls and the translation
rules are trusted. Native source checks cover selected data flow, including
digest, address, WOTS, FORS and path order. The Lean proofs reason about
those algorithms at the node level. They leave the SIMD scheduling, cache
equivalence, underlying SHAKE implementation and general Rust semantics
outside the proof. The prepared-key forwarding checks rely on the existing
cache agreement tests for the optimized traversal.

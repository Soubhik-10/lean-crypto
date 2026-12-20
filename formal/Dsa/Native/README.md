# Native DSA proofs

Run `python3 scripts/check_dsa.py` with the pinned Rust and Lean toolchains.
[The coverage inventory](coverage.json) selects the parameter sets whose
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

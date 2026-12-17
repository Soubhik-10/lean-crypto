# Differential fuzzing

The signature targets compare `lean-sphincs` against the pinned leanVM implementation.

| Target | Input and checks |
| --- | --- |
| `verify_wire` | Compare verification of a 36-byte public key, 36-byte message and arbitrary signature bytes. |
| `mutate_valid` | Apply up to 64 four-byte edits to a fixture selected by the first byte. |
| `sign_differential` | Compare keys, signatures and verification for a 32-byte seed and 36-byte message. Short inputs are zero-padded. |

From the repository root, seed the corpus with the [leanVM vectors](../crates/sphincs/tests/vectors/README.md).

```sh
cargo +nightly-2026-10-20 install cargo-fuzz --version 0.13.2 --locked
sh scripts/seed_fuzz.sh
cargo +nightly-2026-10-20 fuzz run verify_wire -- -max_total_time=600 -max_len=10003 -timeout=120
cargo +nightly-2026-10-20 fuzz run mutate_valid -- -max_total_time=600 -max_len=257 -timeout=120
cargo +nightly-2026-10-20 fuzz run sign_differential -- -max_total_time=600 -max_len=68 -timeout=120
```

Replay a failure with the same target, features and compiler flags.

```sh
cargo +nightly-2026-10-20 fuzz run verify_wire fuzz/artifacts/verify_wire/crash-HASH
```

See the [signature workflow](../.github/workflows/security-tests.yml) for backend
flags and the [aggregate workflow](../.github/workflows/aggregate-fuzz.yml) for
`aggregate_decode` and `aggregate_verify`.

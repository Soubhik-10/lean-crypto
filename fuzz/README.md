# Differential fuzzing

The signature targets compare `lean-sphincs` against the pinned leanVM implementation.

| Target | Input and checks |
| --- | --- |
| `verify_wire` | Compare verification of a 40-byte public key, 40-byte message and arbitrary signature bytes. |
| `mutate_valid` | Apply up to 64 four-byte edits to a fixture selected by the first byte. |
| `sign_differential` | Compare keys, signatures and verification for a 32-byte seed and 40-byte message. Short inputs are zero-padded. |

From the repository root, seed the corpus with the [160-v1 vectors](../crates/sphincs/tests/vectors/v160/README.md).
Keep the 160-v1 corpus separate from historical 144-bit and aggregate inputs.

```sh
cargo +nightly-2026-10-20 install cargo-fuzz --version 0.13.2 --locked
sh scripts/seed_fuzz.sh
cargo +nightly-2026-10-20 fuzz run verify_wire fuzz/corpus/160-v1/verify_wire -- -max_total_time=600 -max_len=6855 -timeout=120
cargo +nightly-2026-10-20 fuzz run mutate_valid fuzz/corpus/160-v1/mutate_valid -- -max_total_time=600 -max_len=257 -timeout=120
cargo +nightly-2026-10-20 fuzz run sign_differential fuzz/corpus/160-v1/sign_differential -- -max_total_time=600 -max_len=72 -timeout=120
```

Replay a failure with the same target, features and compiler flags.

```sh
cargo +nightly-2026-10-20 fuzz run verify_wire fuzz/artifacts/verify_wire/crash-HASH
```

See the [signature workflow](../.github/workflows/security-tests.yml) for backend
flags. The [aggregate workflow](../.github/workflows/aggregate-fuzz.yml) seeds
`aggregate_decode` and `aggregate_verify` with `bash scripts/seed_aggregate_fuzz.sh`.
The program and inputs live under `fuzz/corpus/aggregate-v2`. The verification
harness accepts version 2 frames with 40-byte keys and 40-byte messages.
Replay version 1 frames with their original verifier and program.

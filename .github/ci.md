# CI selection

Every workflow calls `ci-changes.yml`. Its selector reads the Git diff and Cargo
manifests at both revisions, then includes reverse dependencies, including test
and optional dependencies. Lockfile updates follow the changed dependency's
consumers. Jobs that are unrelated to the change are skipped.

| Change | Selected checks |
| --- | --- |
| ML-DSA | The affected crate and `lean-crypto`, plus the shared Lean library and DSA adapter proofs |
| SLH-DSA | The affected crate and `lean-crypto`, plus DSA adapter proofs; no SPHINCS or VM proofs |
| ECDSA or experimental Keccak | The affected crate; no unrelated signature proofs |
| `lean-crypto` | Facade checks; no dependency proofs |
| SPHINCS production code or dependencies | SPHINCS and consumer checks, its Lean models and source verification, fuzzing and benchmarks |
| SPHINCS test vectors | Rust and model conformance checks; no source extraction |
| Verifier code or reference pin | Verifier Rust checks, pinned VM proofs and conformance, aggregate fuzzing and benchmark adapter checks |
| A Lean proof directory | Its proof group: SPHINCS models, SPHINCS source verification, or VM verification |
| Root documentation | Selection checks only |

The shared library checks conditional ML-DSA-44 and leanSPHINCS 160-v1 adapter
models separately from the SPHINCS source certificate. The DSA checker covers
both ML-DSA variants and all three supported SLH-DSA variants, including Rust trait
delegation. Family wrapper models remain conditional on explicit backend contracts.

New crates, shared configuration, selection logic changes and unmapped files run
the full suite. An unavailable or invalid comparison also selects the full suite;
invalid current manifests fail selection. Scheduled and manual workflows run all
of their checks, except the formal workflow's explicit `verifier_only` mode.

Preview a change without running its checks:

```sh
python3 scripts/ci_targets.py --path crates/ml-dsa/src/lib.rs
python3 scripts/ci_targets.py --path crates/sphincs/src/lib.rs --path formal/Verifier/Axioms.lean
python3 -m unittest discover -s scripts -p test_ci_targets.py
```

Each selection job records its packages, checks and fallback reasons in the run
summary. Add new proof groups or harnesses to `scripts/ci_targets.py` alongside a
selection test. `Rust CI` provides one aggregate result for the selected Rust jobs.

# CI selection

Opening, reopening or pushing commits to a pull request runs all workspace tests,
Clippy, formatting, documentation, dependency checks, no_std,
minimum Rust version checks, security tests, fuzzing, benchmark adapter checks
and all CodSpeed suites. `Rust CI` requires all these jobs to succeed.

A full PR uses 19 CI jobs and up to 15 Linux runners concurrently. Rust and
security matrices each use up to three runners. The quality job includes
the benchmark adapter checks. DSA and ECDSA share a CodSpeed job and keep
separate native comparisons.

The advisory [Lean coverage report](workflows/lean-coverage.yml) updates one
PR comment independently of Rust CI. It compares Rust input hashes with
the DSA and 160-v1 manifests. Reproduce it with
`bash scripts/lean-coverage.sh BASE HEAD`. Only the nightly or manually
dispatched proof workflows run the Lean checks.

## Pushes to main

On pushes to `main`, `ci-changes.yml` uses the Git diff and Cargo manifests at
both revisions to select affected crates, their consumers and relevant benchmark
baselines. Lockfile updates follow the changed dependency's consumers.

| Change | Selected checks |
| --- | --- |
| ML-DSA or SLH-DSA | The affected crate and `lean-crypto` |
| ECDSA, Keccak or `lean-crypto` | Affected crates and consumers |
| SPHINCS production code or dependencies | SPHINCS and consumer checks, security, fuzzing and benchmark adapter checks |
| SPHINCS test vectors | Rust and security checks |
| Verifier code or reference pin | Verifier Rust checks, aggregate fuzzing and benchmark adapter checks |
| Formal verification files or root documentation alone | Selection only |

## Formal verification

The [formal workflow](workflows/formal.yml) runs daily at 00:00 UTC on the
default branch. It checks the shared Lean library, DSA proofs, SPHINCS models and
source, VM proofs and Rust conformance. A failed scheduled run opens an issue
labeled `formal` and `ci` with the failed jobs, commit and run link. Further failures
add a comment while that issue is open.

The 144-bit source checks and partial scalar 160-v1 contracts run in separate
jobs with separate evidence. Select `v160` to run the latter manually.

Manual runs support the full suite, `verifier_only` or the separate
[SPHINCS source workflow](workflows/sphincs-source.yml). Manual runs and
cancellations do not open issues.

## Selection details

New crates, shared configuration, selection logic changes, unmapped files and
unavailable comparisons select all applicable checks. Invalid current manifests
fail selection.

Preview affected targets on a push and test the selector with these commands.

```sh
python3 scripts/ci_targets.py --path crates/ml-dsa/src/lib.rs
python3 scripts/ci_targets.py --path crates/sphincs/src/lib.rs --path formal/Verifier/Axioms.lean
python3 -m unittest discover -s scripts -p test_ci_targets.py
```

Each selection job records its packages, required jobs and fallback reasons in the
run summary.

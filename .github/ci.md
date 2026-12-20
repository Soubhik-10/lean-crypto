# CI selection

On pull requests and pushes to `main`, `ci-changes.yml` reads the Git diff and Cargo
manifests at both revisions, then includes reverse dependencies, including test
and optional dependencies. Lockfile updates follow the changed dependency's
consumers. `Rust CI` requires selection and every selected job to succeed, including
Clippy, security, fuzzing, benchmark adapter checks and any requested CodSpeed runs.

| Change | Selected checks |
| --- | --- |
| ML-DSA or SLH-DSA | The affected crate and `lean-crypto` |
| ECDSA, Keccak or `lean-crypto` | Affected crates and consumers |
| SPHINCS production code or dependencies | SPHINCS and consumer checks, security, fuzzing and benchmark adapter checks |
| SPHINCS test vectors | Rust and security checks |
| Verifier code or reference pin | Verifier Rust checks, aggregate fuzzing and benchmark adapter checks |
| Formal verification files or root documentation alone | Selection only |

## Benchmarks

Start the PR title with `perf` (for example, `perf(ml): batch hashing`) or add the
`bench` label to run the affected CodSpeed suites. Changing the prefix or adding
or removing the label refreshes CI. Pushes to `main` refresh affected baselines.
The manual CodSpeed workflow runs every suite. Benchmark adapter tests and
Clippy run whenever selected, regardless of the label.

## Formal verification

The [formal workflow](workflows/formal.yml) runs Mondays at 06:17 UTC on the
default branch. It checks the shared Lean library, DSA proofs, SPHINCS models and
source, VM proofs and Rust conformance. A failed scheduled run opens an issue
labeled `formal` and `ci` with the failed jobs, commit and run link. Further failures
add a comment while that issue is open.

Manual runs support the full suite, `verifier_only` or the separate
[SPHINCS source workflow](workflows/sphincs-source.yml). Manual runs and
cancellations do not open issues.

## Selection details

New crates, shared configuration, selection logic changes, unmapped files and
unavailable comparisons select all applicable checks. CodSpeed still requires
PR opt-in. Invalid current manifests fail selection.

Preview affected targets and test the selector with these commands.

```sh
python3 scripts/ci_targets.py --path crates/ml-dsa/src/lib.rs
python3 scripts/ci_targets.py --path crates/sphincs/src/lib.rs --path formal/Verifier/Axioms.lean
python3 -m unittest discover -s scripts -p test_ci_targets.py
```

Each selection job records its packages, required jobs and fallback reasons in the
run summary.

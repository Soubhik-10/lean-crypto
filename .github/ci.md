# CI selection

Opening, reopening or pushing commits to a pull request runs all workspace tests,
Clippy, formatting, documentation, dependency checks, no_std,
minimum Rust version checks, security tests, fuzzing, benchmark adapter checks
and all CodSpeed suites. `Rust CI` requires all these jobs to succeed.

A full PR uses 19 CI jobs and up to 15 Linux runners concurrently. Rust and
security matrices each use up to three runners. The quality job includes
the benchmark adapter checks. DSA and ECDSA share a CodSpeed job and keep
separate native comparisons.

## Rust formal verification coverage

The advisory [report](workflows/lean-coverage.yml) updates one PR comment.
It measures the share of Rust function definitions with at least one
[reviewed Lean contract](../scripts/lean-coverage/contracts.txt). A property
can apply to just one target or one execution path. The percentage measures
function coverage, with no weighting by lines of code or proof strength.

The reporter parses Git blobs under `crates/*/src` without running PR code.
It excludes `lean-aggregation` and `lean-verifier` from the table and totals.
It includes private functions, methods with bodies and alternative feature
implementations. It skips test-only code. A literal function in a macro
template counts once, as does a definition shared between profiles.
The map distinguishes repeated names by their order in the file.

* The [leanSPHINCS 160-v1](../formal/V160/README.md) entries count selected
  scalar AArch64 contracts. Historical beta.3 entries apply only to revisions
  that define the old root verifier and include its source audit. After the
  switch, a shared Rust definition requires a 160-v1 entry even to count as
  pending. The frozen beta.3 checks cannot certify current Rust code.
* [DSA](../formal/Dsa/README.md) counts only the trait delegation and
  [native operations](../formal/Dsa/Native/README.md) linked through compiler MIR.
  Tests, input hashes and standalone models do not establish Rust coverage.

The initial map uses the sources at `9a020e6`, checked against the
[beta.3 run](https://github.com/Soubhik-10/lean-crypto/actions/runs/51723301549),
the [160-v1 run](https://github.com/Soubhik-10/lean-crypto/actions/runs/51746241293)
and a local `scripts/check_dsa.py` run on that revision. Each proof group
uses the latest successful scheduled run on `main` if its audit and workflow
gates still match the reviewed map. Otherwise it uses the reviewed revision.
The PR report lists the evidence revision for each applicable group.

Changes to proof inputs await a successful nightly. A shared input such as
`Cargo.lock` affects every group. Changes to an audit require review of that
group's theorem map. The formal workflow gates all groups, while the SPHINCS
source workflow gates both SPHINCS profiles. A shared definition counts once.
Any current contract covers it. Otherwise it awaits a nightly if one can
refresh a contract, or needs map review if all its contracts have changed gates.

Reproduce with `bash scripts/lean-coverage.sh BASE HEAD`. Set `PROOF_SHA` to
the successful nightly revision to reproduce a later report. When adding
contracts or changing audit gates, review the theorem statements and Rust
bindings, update the map and reviewed revision, then run
`cargo test --locked --manifest-path scripts/lean-coverage/Cargo.toml`.
Only scheduled and manually dispatched proof workflows run Lean.

## Pushes to main

On pushes to `main`, `ci-changes.yml` uses the Git diff and Cargo manifests at
both revisions to select affected crates, their consumers and relevant benchmark
baselines. Lockfile updates follow the changed dependency's consumers.

| Change | Selected checks |
| --- | --- |
| ML-DSA or SLH-DSA | The affected crate and `lean-crypto` |
| ECDSA, Keccak or `lean-crypto` | Affected crates and consumers |
| SPHINCS production code or dependencies | SPHINCS and consumer checks, security, fuzzing and benchmark adapter checks |
| SPHINCS `src/hash/avx512.rs` or `src/hash/batch.rs` | SPHINCS checks plus `lean-keccak` conformance and `short_inputs` benchmark compilation |
| SPHINCS test vectors | Rust and security checks |
| Verifier code or reference pin | Verifier Rust checks, aggregate fuzzing and benchmark adapter checks |
| Formal verification files or root documentation alone | Selection only |

The Keccak lane test always checks the portable implementation on the standard
x86-64 runner. Its log records whether runtime dispatch also exercised AVX-512VL.
The executable checks leave the separate Keccak permutation proof unchanged.

## Formal verification

The [formal workflow](workflows/formal.yml) runs daily at 00:00 UTC on the
default branch. It checks the shared Lean library, DSA proofs, SPHINCS models and
source, VM proofs and Rust conformance. A failed scheduled run opens an issue
labeled `formal` and `ci` with the failed jobs, commit and run link. Further failures
add a comment while that issue is open.

The standalone job checks 160-v1 scalar key generation, signing and verification.
It also checks the cached parallel signing model. The x86 checks cover only
the SSE2 and AVX2 search loops.
The extraction manifest, translation report, audit logs and negative controls
record the scope of each run.

The nightly beta.3 jobs use the frozen `f751beef` checkout for the historical
Rust and Lean sources. Their evidence stays separate from the current 160-v1
checks and the pinned aggregate verifier.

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

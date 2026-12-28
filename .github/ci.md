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

The advisory [report](workflows/lean-coverage.yml) follows open PRs independently
of Rust CI. Opening, reopening, pushing, retargeting or changing draft status
starts a [request](workflows/lean-coverage-request.yml) with no token permissions
and no checkout. When it succeeds, the default-branch publisher reads the PR
from GitHub and updates the comment. It checks all open PRs if the run has
no unique PR association, after each scheduled proof run and every six hours.
These sweeps also cover conflicts that prevent PR workflows from starting.
Manual runs on the default branch accept one PR number. Refreshes do not run Lean.

The comment identifies the head, base tip, merge base and refresh time.
It measures the share of Rust function definitions with at least one
source-linked Lean contract. A property can apply to just one target or one
execution path. The percentage gives each definition equal weight.

The reporter parses Git blobs under `crates/*/src` without running PR code.
It excludes `lean-aggregation` and `lean-verifier` from the table and totals.
It includes private functions, methods with bodies and alternative feature
implementations. It skips test-only code. A macro template counts once, as
does a definition shared between groups.

The nightly checkers record the Rust definitions they recognize in source,
MIR or extracted control flow. Each row gives a path relative to `crates/`,
a function name in source order (`sign`, `sign#2`, …) and a required theorem.
Lean records the actual required names after checking their declaration
kinds and transitive assumptions. A successful job publishes the joined data
as `coverage-v160`, `coverage-dsa` or `coverage-library`. A missing source
checker output or an unrecognized witness fails collection. Only modules
owned by a checker can receive its automatic bindings. Changes to other
dependencies can invalidate its results. Cleanup is counted separately.

Reviewed maps supplement the checker output only for unchanged source files
and witnesses required by the same successful job. The comments in each map
describe the scope of those links.

* [160-v1](../scripts/lean-coverage/v160.txt) covers scalar AArch64 key
  generation, signing, recovery, verification and facade methods. Parallel
  signing and x86 control flow have narrower, conditional claims.
* [DSA](../scripts/lean-coverage/dsa.txt) covers trait delegation, selected
  compiler MIR and matched source operations. The ML-DSA packing and guard
  proofs and SLH-DSA wrapper and buffer proofs retain backend assumptions.
* [ECDSA, its facade and native SHA-2](../scripts/lean-coverage/ecdsa.txt)
  use separate audits. The P-384 and P-521 proofs check selected Rust
  expressions and call paths. The facade checks dispatch and RNG forwarding.
  The SHA-384 and SHA-512 contracts require `native-sha2`.
* [Keccak and SHAKE](../scripts/lean-coverage/hashes.txt) separate scalar
  Keccak and its assembly wrapper, batched Keccak and scalar `shared-shake`.
  The assembly function, CPU feature probe and portable loop lowering are
  assumptions. The shared lane checker emits bindings for the rotation helper,
  round and permutation loop.
* [Archived beta.3](../scripts/lean-coverage/beta.txt) applies only to old trees
  with the root verifier and its source audit. Its historical evidence at
  `9a020e6` cannot certify live code.

The reporter reads the most recent completed scheduled run on `main`. It
checks the commit, run, job and attempt against GitHub. It ignores expired
artifacts, failed jobs, PR runs and manual proof runs. A failed-job rerun
retains earlier receipts only for jobs whose execution was retained.
Each receipt is validated separately. Missing data makes automatic mappings
unknown for the affected modules. With no usable receipts the comment still
shows the Rust inventory and its changes. Changes to a group's inputs since that
run mark its links pending. A missing witness or a changed file in a reviewed
link needs a fresh checker binding or review. Unmapped names are listed by
source file up to 40,000 bytes.

To reproduce a report from a full checkout, run the trusted
[`fetch.sh`](../scripts/lean-coverage/fetch.sh) step with the Actions environment
and pass its `PROOF_SHA` and `PROOF_RECEIPTS` outputs to
`bash scripts/lean-coverage.sh BASE HEAD`. The reporter tests run with
`cargo test --locked --manifest-path scripts/lean-coverage/Cargo.toml`.
The CI selection job also exercises collection, receipt handling and
publication against local fixtures when the reporter changes.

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

The [formal workflow](workflows/formal.yml) runs daily at 00:17 UTC on the
default branch. It checks the shared Lean library, DSA proofs, SPHINCS models and
source, VM proofs and Rust conformance. A failed scheduled run opens an issue
labeled `formal` and `ci` with the failed jobs, commit and run link. Further failures
add a comment while that issue is open.

The standalone job checks 160-v1 scalar key generation, signing and verification.
It also checks the cached parallel signing model, production configurations,
facade dispatch, search and selected x86 schedules across SSE2 and AVX2 with
and without assembly. The x86 checks cover selected control flow and lane
operations. Whole-crate translation remains limited to the scalar profile.
Independent checks continue after failures when their prerequisites succeeded.
Each failed check still fails its job.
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

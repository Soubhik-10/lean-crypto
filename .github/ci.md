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
source-linked Lean contract. A property can apply to just one target or one
execution path. The percentage gives each definition equal weight.

The reporter parses Git blobs under `crates/*/src` without running PR code.
It excludes `lean-aggregation` and `lean-verifier` from the table and totals.
It includes private functions, methods with bodies and alternative feature
implementations. It skips test-only code. Each map row gives the file relative
to `crates/`, the function name in source order (`sign`, `sign#2`, …) and a
required Lean theorem. A macro template counts once, as does a definition
shared between groups. The comments next to each row delimit its claim.

* [160-v1](../scripts/lean-coverage/v160.txt) covers scalar AArch64 key
  generation, signing, recovery, verification and facade methods. Parallel
  signing and x86 search have narrower, conditional claims.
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
  assumptions. The shared lane round has a checked expression correspondence.
  The lane rotation helper and permutation loop remain unmapped.
* [Archived beta.3](../scripts/lean-coverage/beta.txt) applies only to old trees
  with the root verifier and its source audit. Its historical evidence at
  `9a020e6` cannot certify live code.

A reviewed revision pins each group's required names, selectors and workflow
gates. The reporter considers only the latest successful scheduled run on
`main` supplied by the workflow. A live group needs a run at or after its
review with unchanged gates. Until then its evidence column is empty.
A changed gate on the PR requires map review even after another successful run.
Changes to other proof inputs await the next matching nightly. The formal
workflow and shared Lean audit gate all groups. The SPHINCS workflow gates
both SPHINCS profiles. For shared definitions a current contract takes
priority, followed by a pending contract, then one requiring review.
The report lists unmapped names by source file separately from both pending
and review counts. This list is capped at 40,000 bytes in the PR comment.

Reproduce with `PROOF_SHA=<successful-scheduled-sha> bash scripts/lean-coverage.sh BASE HEAD`.
When changing a map or gate, review the theorem statements, target and Rust
bindings, update the group's reviewed revision and run
`cargo test --locked --manifest-path scripts/lean-coverage/Cargo.toml`.
Use a checkout with full history. Only scheduled and manually dispatched
proof workflows run Lean.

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

# lean-crypto

## Commits and pull request titles

Use Conventional Commits with a required scope for every commit and PR title.
Write `type(scope): summary` with a short imperative summary and no trailing period.

Choose the type by intent, such as `feat`, `fix`, `perf`, `refactor`, `test`, `docs`,
`ci` or `chore`. Use the scope of the main change. Use `formal` for Lean proofs,
`slh` for SLH-DSA, `ml` for ML-DSA and `sphincs` for leanSPHINCS. Other scopes
include `ecdsa`, `keccak`, `crypto`, `aggregation`, `verifier`, `bench` and `repo`.

- `test(formal): check the SLH-DSA adapter contracts`
- `perf(slh): reuse the SHAKE buffer during signing`
- `fix(ecdsa): preserve leading zeroes in P-521 signatures`
- `ci(bench): select curve benchmarks for ECDSA changes`

## Merging

- Use **Squash and merge** for every PR. Check that the final commit subject
  follows the same scoped format. With GitHub CLI, use `gh pr merge <number> --squash`.
- Never create merge commits. If a branch needs an update, fetch and rebase
  it onto the latest base branch. Keep one commit per merged PR on `main`.

# Migrating leanSPHINCS records

The crate root and `lean_sphincs::v160` expose the same signer. The `v160`
feature is optional and has no effect on the selected implementation.

- Store the scheme and protocol with each record. `Scheme::LeanSphincs160`
  identifies the current format. `Scheme::LeanSphincs` is reserved for
  records with 36-byte keys and messages and 5,646-byte signatures.
  Reject ambiguous records. Keep archived bytes unchanged.
- Generate fresh keys, register their public keys separately and discard old
  signing caches. Supply all 40 message bytes using the application encoding.
  Do not pad or truncate older messages.
- Reserve a request in durable storage before each signing attempt, including
  retries. Coordinate the 130,687-request limit per seed across devices and
  backups. Stop if the budget is exhausted or accounting becomes unreliable.
- Build protocol 13 aggregates from matching inputs. Keep the original verifier
  and program for archived proofs. The last pre-migration checkout was
  `f751beeff890e55645951216a1cd095275e35cc3`.

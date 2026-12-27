# Native DSA proofs

The daily DSA check also requires Rust 1.97.1 targets `thumbv7em-none-eabi`
and `riscv32i-unknown-none-elf`. The evidence records both target configurations
and optimized MIR alongside the 64-bit host. `MlEmbedded` proves the masked
RV32I loop and direct Thumb multiplication agree for every short call, including
the two division operands. It assembles the polynomial product, reuses the
three-fold reduction, and proves agreement with the host residue and both
decomposition divisions. The twiddle result applies to canonical inputs.
The MIR matcher and compiler, including inlining, casts and target selection,
remain trusted. These are arithmetic results at the polynomial and decomposition
calls. They do not establish transform order, machine timing or code generation.

Run `python3 scripts/check_dsa.py` with the pinned Rust and Lean toolchains.
Files under [required/](required/) register the parameter sets whose
native theorems must be audited. The family source manifests pin the reviewed
production inputs. The checker compiles the selected families with the locked
release profile, validates selected MIR bodies, and generates Lean definitions
for the matched operations and parameter initializers. The MIR checker is a
trusted, deliberately small reader for Rust 1.97.1.

The existing adapter proofs still use abstract signing and verification
operations. Native theorems below that boundary establish specific arithmetic,
encoding, and tree properties. The proof scope for each family is documented
with its native modules. SHAKE, full Rust-to-Lean equivalence, cryptographic
security, timing, and zeroization are outside these results.

The specifications use [FIPS 204](https://csrc.nist.gov/pubs/fips/204/final)
and [FIPS 205](https://csrc.nist.gov/pubs/fips/205/final).

## SHAKE SLH-DSA

The scheduled DSA job checks each variant's `source`, `verifier`, `prepared`,
`buffers`, `construction`, `batch`, `batched_signing` and `live_verifier` theorems alongside
`parameters` and `core`. Each row uses its own dispatch,
key sizes, signature layout and digest split. All widths are bytes except
the tree index.

| Native namespace | Wrapper SK / PK / signature | Top cache | Native digest FORS / tree / leaf | Tree bits | Primitive contract |
| --- | ---: | ---: | ---: | ---: | --- |
| [SlhDsaShake128s](SlhDsaShake128s.lean) | 64 / 32 / 7,856 | 16,352 | 21 / 7 / 2 | 54 | SHAKE256, 16-byte nodes |
| [SlhDsaShake256s](SlhDsaShake256s.lean) | 128 / 64 / 29,792 | 16,320 | 39 / 7 / 1 | 56 | SHAKE256, 32-byte nodes |
| [SlhDsaShake256f](SlhDsaShake256f.lean) | 128 / 64 / 49,856 | 960 | 40 / 8 / 1 | 64 | SHAKE256, 32-byte nodes |

The [trusted checker](../../../scripts/dsa_slh_wrapper.py) matches the
wrapper method bodies and argument order in the pinned Rust sources.
It checks the expanded release MIR calls and promoted parameter tables,
extracts the RNG context guard, widths and address domains and emits
`RustSlhApi`. It matches the complete native signing and top-tree builder
bodies and the slice sizes before emitting the row and byte operations.
The controls bypass the hashes. They check that the matcher rejects
incorrect root dispatch, an inverted root check, a shifted seed, a
skipped selected leaf, a shifted authentication write, premature signature
and cache writes, an early RNG draw, swapped message and context, a
shifted address field, reversed children in each tree builder and reading
the current node instead of its sibling. The verifier controls shift the
XMSS path start by one node and shorten the final comparison by one byte.
Both must fail the whole-body check independently of source hashes.

* [SlhWrapper](../SlhWrapper.lean) relates those normal-return operations
  to the family model. It covers the three key-generation draws, byte
  imports and exports, redacted signing-key formatting, both signing modes,
  draw width and failure, context and output limits and the raw verdict.
  Raw imports preserve arbitrary exact-size encodings. `checked_import` also
  requires agreement with the supplied public-root function. Successful signatures verify
  under a generated or consistent secret key.
* [SlhWire](SlhWire.lean) accounts for the complete signature, including
  authentication paths. [SlhEngine](SlhEngine.lean) instantiates the
  [native tree proofs](Slh.lean) with addressed hashes, models both message
  hashes and discharges the family model's backend correctness premise.
  Verification uses public data only. The 256f theorem `all_tree_bits`
  proves equality to the full big-endian tree word.
* [SlhVerify](SlhVerify.lean) proves both directions of acceptance for
  arbitrary public key, context, message and signature bytes. The checker
  matches the complete verifier, digest split and index transition. It reads
  the context and key-length guards from release MIR and checks the
  full-width comparison. The proof relates the guarded result to a successful
  public key import and `verifyWithContext`, with no signing premise.
  See [the verifier assumptions](SLH-DSA.md) for the hash and SIMD boundaries.
* [SlhCache](SlhCache.lean) proves the stored rows omit only the root.
  Their parent hashes reproduce the one-pass tree root. For every leaf
  the sibling slices at `(index ^ 1) * N` and row skips of `count * N`
  yield that tree's authentication path. The proof follows the lower
  layers until the final tree index reaches zero.
  `Slh.Engine.prepare_iff` characterizes successful preparation by exact
  storage length, matching root and cache contents. All generated keys
  prepare successfully at the listed widths. For any successfully
  prepared key, `prepared` proves equality of deterministic and randomized
  results for every message, context and destination length, including
  requested draw width, RNG errors and signature bytes for the same draw.
* [SlhEffects](SlhEffects.lean) tracks the initial and final slices for
  ordinary and prepared signing. A missing write (`none`) leaves the whole
  destination intact. Invalid lengths prevent both writes and draws. A
  failed draw can change the private temporary but leaves the destination
  untouched. The proof compares the randomizer, FORS and XMSS writes to
  the owned signature for the same draw, for arbitrary initial bytes.
  Preparation rejects a wrong cache length before any write. With the
  right length it fills every public row before comparing roots. A root
  mismatch therefore leaves the computed rows in place and returns no
  prepared key.

* [MlSampling](MlSampling.lean) tracks the accepted prefix across arbitrary
  refills, the nibble and mask decoders and the first admissible position
  for each challenge sign. Each matrix lane projects to a separate scalar
  stream, including inactive lanes in the last batch. The parameter layouts
  cover both widths and the 16 and 30 matrix positions. Successful sampling
  assumes enough accepted candidates and positions.
* [MlMatrix](MlMatrix.lean) derives the packed SHAKE128 state for rho,
  column and row. It checks each 168-byte refill against the scalar reader,
  including the initial permutation. The selected prefix agrees after any
  number of refills. Unused lanes receive no writes. The source matcher
  rejects an inverted scalar fallback independently of source pins.

The proof treats SHAKE as a deterministic function on concatenated byte
slices with the requested output width. Rust slice and array operations,
standard Result and formatting behavior, RNG calls and the translation
rules are trusted. Native source checks cover selected data flow, including
digest, address, WOTS, FORS and path order. The Lean proofs model tree
construction with fixed-width nodes and cache reads with byte slices.
The buffer proofs assume exclusive access, normal returns and that the
native hash and path routines fill the specified slices. They do not cover
unwinding, the underlying SHAKE implementation or general Rust semantics.

### Batched WOTS+ and FORS

The [combined signing proof](SLH-DSA.md#two--and-four-lane-signing)
instantiates the checked-key and signing contracts with each profile's
`batch` result.
[SlhBatch](SlhBatch.lean) checks the serialized state of `short_hashes`
against [SHAKE256](../../LeanCrypto/Shake.lean). The seed, address, value
and optional right child occupy consecutive little-endian words. For
32-byte children, both padding bits are in word 16. Output lane j
retains the first n bytes of the same message's independent result.

[SlhSchedule](SlhSchedule.lean) tracks chain indices through the 16-slot
recovery windows. Every full issue advances the active chains. Completed
jobs preserve their destinations and only unfinished jobs are refilled.
The queue has space after at most 15 issues. Scattering by chain index
recovers scalar order before hashing the endpoints. The proofs include
the three checksum chains, signing at either endpoint, full and residual
FORS leaf groups, selected secret copies and the sibling order and
global index at each path level.

The [source matcher](../../../scripts/dsa_slh_batch.py) checks the
production loops and both two- and four-lane configurations. Controls
change the output lane order, suffix position, refill destination,
selected secret and its lane before matching, independently of the file pins.
The trusted lowering interprets slices and loops as ordered operations
on lists and models temporary arrays by their live entries. The named
`Batch.Contract` is the same word and permutation interface used by
`MlMatrix`. The [lane proof](../../SharedShake/Lanes.lean) supplies it
for both kernel widths. `selected_eq` covers the seeded scalar calls on
partial groups and other targets. Rust configuration, byte grouping,
the vector library, generated instructions and hardware remain trusted.

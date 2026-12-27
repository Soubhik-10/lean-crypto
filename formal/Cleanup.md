# Signing and hash cleanup

Run `python3 scripts/check_cleanup.py` with the repository Lean toolchain
on x86-64. The daily library job keeps the MIR, generated Lean, named
results, input digests, compiler identity, active features, location maps
and negative controls in `formal/.cache/library-evidence/cleanup-*/`.

## What the check establishes

[The projection](../scripts/cleanup_mir.py) reads Rust 1.97.1 dev MIR
after drop elaboration, before release optimizations can remove local
names. It starts at bb0 and follows normal successors, including both
sides of branches, loop backedges and Result exits. A visit is keyed by
block, ordered live slots and compiler drop flags. It records acquisitions, local moves, transfers
to a new owner, direct wipes, guard drops and returns. A recognized
destructor expands to a wipe followed by release under the field contracts
below. A manual wipe retires the modeled contents in place. Direct accesses
to a projected local require a live slot until it is moved or wiped. A
subsequent access requires reinitialization.

[Lean](Cleanup.lean) checks the projected block transitions. Forgetting
block numbers permits extra paths. The proof covers every finite
concatenation with matching stacks, including arbitrarily many retries.
Each release consumes a matching wipe immediately before it. Guard drops
must also match the stack head. Each return requires an empty frame.
Only a secret owner can transfer out. Publishing a completed signature is
a separate event, allowed only for locally owned signature storage.
Borrowed slots, public caches and caller-owned signature outputs have no
local cleanup obligation. Reference arguments
are classified from the MIR header and debug names. Field inventories,
formatting, selected output stores and manual wipes outside the projection
are checked at the Rust source level in
[cleanup_dsa.py](../scripts/cleanup_dsa.py) and
[cleanup_buffers.py](../scripts/cleanup_buffers.py).

## First panic during a call

The daily job checks a separate unwind result for each family. At each
unwinding call or assertion in a guarded frame, the destination has not
yet been initialized. Argument moves have already occurred. The checker
follows the cleanup blocks, resolving conditional drops from the flags on
that path. It records the block numbers, flags, pending destination and
ordered guard drops. Immediate propagation (`unwind continue`) drops nothing.
Unknown flag writes, unsupported cleanup instructions and cycles fail the
check. The evidence retains every site even when the generated Lean shares
a proof between identical obligations.

`Cleanup.unwind_checked` checks that the drops are exactly the live guards in
stack order, exclude the pending destination and leave the stack empty
before propagation. `Cleanup.signing_rng` requires four signing draws. The
checker traces the unique mutable borrow through `DerefMut` and a full
slice for ML-DSA, `DerefMut` and `as_mut_slice` for SLH-DSA, and `AsMut`
for P-384 and P-521. A panic during any of these draws drops the identified
owner, even if only a prefix has been filled. The RNG and its internal
state remain external. Other reference chains are outside this alias check.

| Family | Examples checked during unwind | Outside the unwind projection |
| --- | --- | --- |
| ML-DSA | Expansion guard, eta reader and block, mask buffers, attempt scratch. The inner `w` owns the array while `y_ntt` is being constructed. Its move changes the owner slot for subsequent calls. | Array construction before guard initialization, raw challenge bytes and caller output |
| SLH-DSA | Imported key until transfer, random bytes, grouped and scalar FORS guards, batched WOTS+ guard | Manually wiped vector lanes, scalar chains and borrowed top-tree storage |
| P-384 and P-521 | Guarded scalar, private bytes, nonce bytes and per-attempt scalar guards | Manually wiped sampling bytes, projective point and wide product buffers, external nonce state |
| 160-v1 | Live secret readers, initialized reader array and tree kind | Partial array construction, borrowed key, manual PRF, randomizer and output wipes, node copies |
| In-tree hashes | SHAKE columns, work and consumed absorber. SHA-2 schedule, working words, round temporary and consumed hash state. | Unguarded intermediate words and exported digests |

The guarantee starts after each tracked local is initialized. It requires
the modeled wipes and destructors to return normally. It excludes a panic
inside one of those destructors, a second panic during cleanup, and aborts.
The explicit manual wipes below are checked on normal paths only.

The Rust compiler, normal Rust ownership and destructor semantics, the
narrow MIR projection and source recognizers are trusted. The contracts
assume `zeroize` 1.9.1 clears the addressed scalar, array or slice and
`Zeroizing` invokes it on drop. Casts to mutable word slices must cover
the represented state. A transfer to the caller depends on eventual drop
by that caller. These are Rust-level obligations on named storage. They
exclude leaks, hidden copies from moves, implicit argument or
return slots, optimizer behavior, registers and physical erasure. The gate
checks no timing or information-flow property of the arithmetic.

[The audit](CleanupAudit.lean) requires the five generated family results,
the path theorem, the release and return lemmas, caller storage and clone
independence. It checks all declarations in the namespace. The controls
exercise changed source, a premature MIR return, a removed wipe,
a post-wipe access, a missing required theorem and a new assumption
independently of hashes. Additional MIR controls redirect the RNG borrow,
bypass its unwind drop and clear the inner `w` drop flag before the move.

## ML-DSA

The caller owns the 32-byte seed. Expansion derives a 128-byte guarded
buffer. Each completed eta sample moves its polynomial to the key under
construction and drops its 136-byte block before its XOF reader. Each
matrix row drops the temporary `t` polynomial. The completed key takes
ownership of `SecretMaterial` and the expansion buffer drops. Dropping the
key clears `k`, `s1_ntt`, `s2_ntt` and `t0_ntt` in declaration order.
`Poly::zeroize` clears its coefficient array. The public cache contains
the matrix, transformed high parts and public-key hash, alongside the
encoded public key. Only the encoding appears in verifying-key Debug
output. Signing-key Debug exposes no fields.

The length checks precede the randomized draw. On a draw error the
32-byte guard drops, including after a partial fill. Otherwise the
64-byte mask seed persists across attempts. Each mask sample drops its
pending word and then its 640-byte buffer. The transformed mask
`y_ntt` drops when `w` moves out of its inner block. Each row drops
`cs` or `ct0` before the corresponding rejection test.

| Exit from the attempt | Guard cleanup in order |
| --- | --- |
| First rejection | `c_ntt`, 48-byte trial challenge, 192-byte packing buffer, `w`, `z` |
| Second rejection | Hints, then the same five buffers |
| Success | Write response, challenge and hints to the signature, then drop the same guards as on second rejection |

A retry reuses the mask seed. Exhaustion and success both release the mask
seed and then the randomized caller's draw guard, if present. Rejected
attempts leave signature storage unchanged. No clearing claim covers
unguarded arithmetic temporaries, challenge-sampling sign bytes, the
single-byte sampling buffer, or copies made while returning values or
constructing arrays.

## SLH-DSA

Raw import copies only an exact-width key. The caller retains the input.
On a checked root mismatch the imported key drops and clears its full
array. On success ownership moves to the caller, with the same cleanup
at eventual drop. `to_bytes` exports a separate unguarded copy under
caller control. Signing-key and prepared-key Debug expose no fields.

A prepared key borrows the signing key and caller storage. A length
mismatch leaves that storage alone. Otherwise the cache receives public
WOTS+ leaves and successive parent rows below the root, including when
the final root comparison fails. The cache persists. Randomized signing
checks lengths before drawing. Its guarded randomness drops on draw
failure and on return from the signing call.

Scalar FORS copies the selected secret into signature storage, hashes it
to a public leaf and explicitly clears the working value. The grouped
path guards an array across both hash calls, with the selected copy
between them. Its public leaf cache receives the second outputs before
the guard drops. The partial-group fallback guards each value separately.
On the supported tree sizes and lane widths the leaf counts divide evenly,
so this fallback is an edge case outside normal full-group traversal.

Batched WOTS+ keeps a guard per group through all 15 steps and endpoint
absorption. Each short hash clears the extracted lanes after copying each
output word, then clears the 25-word vector state. Scalar chains,
including tails, overwrite the working value through the public endpoint
without an explicit final wipe. The emitted FORS secret, selected WOTS+
values and authentication paths are intentional signature bytes.

## P-384 and P-521

An invalid length returns before import. An invalid value drops the
owned scalar. The random sampler clears all 72 bytes before returning a
valid candidate or dropping a rejected one. A valid scalar passes to
`from_scalar`. The projective result is cleared before checking the affine
conversion. Both handled conversion failures release the scalar. Success
transfers it to the signing key. Its destructor clears the underlying
limbs. Debug shows the redaction and public key only. The public point
and coordinates persist. A private `to_bytes` copy belongs to its caller.

Empty prehashes return before any entropy draw. Partial draws on error
still drop the entropy guard. After a successful draw, the private bytes
and nonce buffer are guarded. The inner signing loop keeps `e` and `d`
across attempts. Each attempt clears the projective point before checking
its affine coordinate, including the handled failure path. The failure
edge is modeled without asserting reachability for a valid nonce. When
either component is zero, the sum, product, inverse and nonce drop before
retry. Success returns the two components after the same drops. Function
exit releases `d` and `e`, then the outer caller drops nonce bytes,
private bytes and entropy in that order.

Each generator row explicitly clears the old result after doubling and
after addition, and clears the selected point. The scalar is cleared on
exit. Point clearing covers all three coordinate arrays. Multiply and the
specialized square clear the product buffer. The other square delegates
to multiply. Copies such as doubled points, sums, field intermediates,
and the internals of the external nonce generator remain outside the claim.

## leanSPHINCS 160-v1

A prepared key retains a borrowed seed, a public key and a top tree of
nodes and surrogates. Debug exposes no fields. One-shot and prepared
signing borrow these inputs. The expansion, top root, batched FORS and
WOTS+ readers drop locally. The scalar FORS reader moves into the tree
kind and drops in `build_tree`. This check uses shared SHAKE and the
parallel feature. Scheduling and feature equivalence are separate claims.

Three named results check the normal returns of the explicit array wipes.
The projection retains each distinct sequence of lifetime events and the
result constructor, omitting repeated accesses already checked by the
frame proof. It matches a mutable borrow of the full array to the
corresponding `Zeroize::zeroize` call.

* `Cleanup.sphincs_prf` covers the five 32-byte `sk_prf` locals.
  `key_gen` and `SigningKey::from_seed` clear the unused value immediately.
  `sign_with_limit`, `SigningKey::sign` and `sign_parallel` clear it after
  deriving the initial randomizer and before entering `sign_prepared`.
* `Cleanup.sphincs_input` checks the 112-byte randomizer frame. The hash
  borrows the frame and the caller clears it before returning the node.
* `Cleanup.sphincs_serialized` distinguishes the three exits. Randomizer
  exhaustion precedes initialization of `serialized`. A counter error at
  any layer clears all 6,772 bytes, including FORS and completed layers,
  before reporting that layer. Only the copy into `Ok` publishes the
  completed signature. No wipe is required for this successful output.

Controls remove array wipes, change the reported layer and redirect the
MIR counter failure branch straight to the original error, leaving the
wipe instruction present but unreachable.

The selected FORS secrets and WOTS+C chain values in successful signatures
are intentional outputs. The manual wipes do not cover copies in the
expansion tuple, reader return arrays, randomizer digest or candidate
nodes. Scalar FORS passes secrets through `tree_leaf` and recursive
`build_subtree` results. Batched FORS uses per-lane secrets and a values
array. WOTS+C uses scalar chain inputs and working nodes, or grouped
values and packed inputs. Those temporaries, the payload in `HashContext`
and its clones, and the hash implementation's internal copies have no
separate clearing guarantee here.

## Hashes

The shared SHAKE state and reader each clear 25 words then the cursor
at drop. Finalization copies state into a new reader and drops the
consumed absorber. A clone holds a separate obligation. The permutation
drops work then columns. Native SHA-384 and SHA-512 clone their buffered
state by value. Finalization writes the digest before dropping the state,
which clears words, the 128-byte buffer, used count and byte count.
Compression drops each round temporary, then the working words and
schedule. Internal unguarded permutation and round temporaries, external
SHAKE and SHA-2 implementations and third-party nonce-generator state
have no independent cleanup guarantee here.

# SLH-DSA native checks

Each active variant checks the compiled SHAKE parameter initializer, exact
signature length and bounds for the digest buffer, tree masks and FORS indices.
The digest fold and mask execute the modeled operations extracted from rustc MIR.
The extraction treats the standard slice iterator as forward byte iteration.

The tree model proves that the streaming stack builds the specified root and
writes the selected sibling path, for XMSS and arbitrary FORS blocks. WOTS+
chain splitting, FORS recovery and hypertree recovery compose into a signing
round trip after digest computation, over logical signature nodes. This
round trip assumes shared digest fields and the same addressed hash
operations. The address proof covers the encoded model.

## Public verification

[SlhVerify](SlhVerify.lean) starts from four independent byte slices.
The guard accepts 255 context bytes and rejects 256. It rejects incorrect
key lengths and any short or trailing signature. For a signature of the
required size, `consume` proves that the randomizer and all FORS and XMSS
rows have their expected widths. Re-encoding the parsed rows recovers the
whole payload, including every authentication sibling. The `zip_sizes`
proof rules out silently discarding a FORS target or WOTS+ chain.

The digest uses the randomizer, complete imported public key and pure-mode
message frame. The seed alone prefixes the addressed hashes. The 256f
`verifier_tree` theorem applies `all_tree_bits` to the actual eight-byte
digest field. For a machine word of at least 32 bits, replacing the leaf
cast and each shift and mask with the model's transitions preserves the
indices. The proof follows the addressed WOTS+ steps and endpoint order,
FORS roots, sibling order and parent addresses through every layer. The
last comparison uses the entire public root. Each variant's `verifier`
states equivalence with key import followed by the public predicate for
arbitrary inputs, even when the key has no associated signing witness.

`HashContract.stream` requires SHAKE on the concatenated updates.
`HashContract.tweak` requires each scalar or projected SIMD call to hash
the seed, full address and data in that order. It does not assume a valid
signature or any property of the result beyond implementing those calls.
The [source checker](../../../scripts/dsa_slh_wrapper.py) matches the
Rust verifier and selected release MIR operations. This is a trusted
translation of slices, loops, casts and calls. The public predicate is
independent of the choice of schedule.

## Live verification schedules

[SlhLiveWots](SlhLiveWots.lean) models the 16 nodes and steps, the active
array and its count. Arrays are functions with bounds proved at their
uses. The prefix below count contains exactly the unfinished indices
already scanned, in order. Each full group snapshots that prefix. A lane
reads its own node and uses the absolute chain index and current step in
its address. Unique destinations let the model write all nodes and steps
together, then compact the surviving indices in the original lane order.
Every full iteration advances the live steps, so fifteen iterations suffice
before the next refill. Digits at fifteen stay untouched. The remaining
active prefix finishes with scalar walks. Each window absorbs all sixteen
endpoints once in signature order, then the scalar tail handles the three
checksum chains. Without SIMD the scalar path starts at chain zero.

[SlhLiveVerify](SlhLiveVerify.lean) identifies every group of FORS rows
with its slice of the original signature. The word at
`lane * (height + 1) + level` is the selected value at level zero or
the corresponding sibling thereafter. Each lane uses the low bit before
shifting for its parent address. The grouped roots followed by the scalar
remainder have the same order as the input paths.

Each profile's `live_verifier` proves the resulting verdict for arbitrary
input slices, with at least 32-bit indices. The selected two- or four-lane
path assumes little-endian word round trips and lane-wise projection of
the permutation. The scalar fallback needs neither assumption. Both use
the same SHAKE permutation model. The compiler, feature selection,
intrinsics and Rust slice semantics remain trusted. The daily
[batch matcher](../../../scripts/dsa_slh_batch.py) rejects a changed
destination, a double increment on refill and a missing FORS stride word
independently of the source digests.

## Checked keys and signing

[SlhConstruction](SlhConstruction.lean) instantiates checked import with the
top XMSS tree at layer `layers - 1`, tree zero. The daily checker matches the
seed slices and root call in `from_bytes_checked`, the promoted parameter
table and arguments in release MIR, and the body of `Params::public_root`.
A checked encoding has exactly four fields. Its fourth field must match
the root computed from the first and third. The PRF field is used when
signing and does not affect import. The 256s and 256f encodings both have
128 bytes. The same bytes pass both checks exactly when the embedded root
matches both trees. Raw import tests only length. With an exact cache size,
successful raw import followed by preparation is equivalent to checked
import of the same key. All generated keys pass unchanged.

The stack invariant relates fifteen slots and a byte slice to the logical
tree after each push. Remaining merges plus the current level equal the
tree height, which is at most fourteen. A sibling replaces exactly the
node at byte offset `level * N`. The proof follows the selected FORS
secret and WOTS+ signature, ordered roots and each layer's shift and mask.
For a prepared key, the top layer reads the cached path. Both paths
produce the same exact wire bytes for any supplied random field or the
deterministic public seed. The public verifier accepts these bytes for
the same message and context. The existing buffer results apply to
invalid contexts, wrong destination lengths and failed random draws.

## Two- and four-lane signing

[SlhBatchSigning](SlhBatchSigning.lean) derives `Construction.Ordered`
from the WOTS+ and FORS schedules for both widths. Complete groups and
the scalar tail visit each chain in order. The recorded signature slots
include digits zero and fifteen. The FORS group preserves the global
address and selected secret even when only part of the group is live.

`stream_eq` relates incremental updates to SHAKE256 on the concatenated
bytes. `tweak_eq` relates each scalar call or selected packed lane to the
same addressed hash used by the signing model. The other lanes can have
unrelated addresses and children. These facts establish the verifier's
`HashContract`. Word loads and stores must round-trip bytes, and each
packed permutation must project to the scalar permutation in lane order.

Each profile's `batched_signing` starts from a checked key, exact cache
and signature buffer sizes and a valid context. It derives successful
preparation, identical ordinary and cached signature bytes for the same
randomness, and public acceptance. The 256f `batched_tree` result uses
all eight tree bytes from the streamed digest. The proofs assume normal
execution, exclusive buffer access and the trusted Rust translation.
They cover the projected calls and schedules. CPU dispatch, the vector
library, the permutation implementation and compiler remain trusted.

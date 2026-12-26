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
translation of slices, loops, casts and calls. Batched scheduling is
projected to individual chains and paths in wire order. The proof allows
an arbitrary split between batched and scalar steps within each chain.
It does not verify the SIMD refill scheduler, lane transport, SHAKE
implementation or compiler.

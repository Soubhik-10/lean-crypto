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
operations. The address proof covers the encoded model. SHAKE and the rest of
the Rust call graph remain outside the source linkage.

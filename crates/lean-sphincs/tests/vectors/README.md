# Pinned 144-bit conformance data

Copied unchanged from `leanEthereum/leanVM` at
`f0e952ad405402a2b092b39ba744c1efa8481ded`, directory
`crates/lean_sphincs/tests/lean_sphincs`.
The upstream source is dual-licensed MIT/Apache-2.0; see its repository licenses.

`known_answer.hex` contains the public key and signature for the 32-byte seed
`seed[i] = 37 i + 11` and 36-byte message `message[i] = 7 i + 3`, modulo 256.
`known_answer_rejects.hex` contains 21 rejected key/message/signature triples,
including six isolated WOTS target-sum violations. Tests additionally mutate
every byte and compare generated cases to the pinned reference implementation.

Check these exact upstream files with `sha256sum -c LEANVM_SHA256SUMS` from this directory.
The older JSON fixtures are replaced by these current reference outputs.

# Pinned leanSPHINCS conformance data

The [v160 fixtures](v160/README.md) cover the only standalone leanSPHINCS
profile. Its public keys and messages have 40 bytes each and its signatures
have 6,772 bytes. The fixture directory records the reference revision,
generation inputs and checksums.

The files in this directory preserve the historical beta.3 encodings from
leanVM revision `c61a17c4349fc810cb3715cf6d7ae71a871da365`, under
`crates/lean_sphincs/tests/lean_sphincs`. Their checksums are in
`LEANVM_SHA256SUMS`. The 160-v1 API rejects these encodings.

`known_answer.hex` contains the 36-byte public key and 5,646-byte signature
for the 32-byte seed `seed[i] = 37 * i + 11` and 36-byte message
`message[i] = 7 * i + 3`, modulo 256. `known_answer_rejects.hex` contains
21 rejected key, message and signature triples.

The reference source is dual-licensed MIT/Apache-2.0. Its license files are
retained here.

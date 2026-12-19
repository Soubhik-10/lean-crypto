# Pinned leanSPHINCS 160-v1 vectors

Copied from leanVM at `9e2be15fa108cebd2b374f20e7e5955af6cacdbf`
(`bindings-v0.25.0`), directory `crates/lean_sphincs/tests/lean_sphincs`.
The source uses the MIT/Apache-2.0 licenses.

`known_answer.hex` is the complete upstream file. Its lines contain the public
key and signature for `seed[i] = 37 * i + 11` and
`message[i] = 7 * i + 3`, modulo 256. The 40-byte message has nonzero trailing
bytes.

`independent.hex` contains nine unchanged lines from upstream `reference.hex`.
They cover a standard signature, a high counter, the maximum top leaf and
digit sums one above and below the target at each layer.
Upstream attributes these vectors to the independent
leanSPHINCS implementation at `d06a1ad1e1173ff2a8fcdcfd7233e633ab85423f`.
The fields are the case name, expected verdict, public key, message and signature.

The upstream complete-file SHA-256 hashes are

```text
36de3fc35da014653adf9b31152243c7a0dabe196dcc70dacf3cbe67e3893b3a  known_answer.hex
cf20ff08b7939f8d2d4aae5183ce1bfcb8e8c74375d760284b37284c140893cb  reference.hex
```

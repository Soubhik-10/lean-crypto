# Signature fixtures

The binary files contain raw, concatenated fields. The tests specify byte counts.
NIST cases use the external pure-mode interface in the
[ACVP sample data](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files)
at revision `c719d09`, from `internalProjection.json`.

* `ml-dsa-44.bin` is ML-DSA-sigVer-FIPS204 case 3, with
  `pk || signature || context || message`.
* `ml-dsa-65.bin` uses the same layout for ML-DSA-sigVer-FIPS204 case 32.
* `ml-dsa-65-der-prefix.bin` contains `pk || signature` from the
  [Tempo raw-key fixture](https://github.com/tempoxyz/tempo/blob/e494b706dd2fe65fd956d6ef6b495348093165a6/crates/primitives/src/crypto/fixtures/ml_dsa_65_der_prefixed_key.txt).
  The raw key begins with an ML-DSA-44 SPKI header. The message is 32 bytes
  of `0x44` and the context is empty.
* `shake256s.bin` uses `sk || signature || context || message` from
  SLH-DSA-sigGen-FIPS205 deterministic case 252. The published test key
  includes the public key in its second half.
* `shake256f.bin` uses the same layout for SLH-DSA-sigGen-FIPS205 case 97.
* `shake128s.bin` uses the same layout for SLH-DSA-sigGen-FIPS205 case 219.
* `shake128s-tempo.bin` contains `pk || pure signature || prehash signature`.
  It uses Tempo's round-trip test inputs and an independent implementation.
  With `@noble/post-quantum` 0.8.0, call `slh_dsa_shake_128s.keygen` with
  16 bytes each of `07`, `f8` and `07` concatenated in that order. Sign 32
  bytes of `11` (hex) with an empty context and `extraEntropy: false`.
  For the second signature use `.prehash(shake256_64)` from
  `@noble/hashes` 2.5.0 on the same message and key.

* The ML-DSA signing fixtures contain `seed || pk || signature`. The seed and
  public key are ML-DSA-keyGen-FIPS204 cases 1 and 26, respectively. Generate the
  key with @noble/post-quantum 0.8.0, @noble/curves 2.5.0 and @noble/hashes
  2.5.0, and check the encoded public key against NIST before signing
  the ASCII message `lean-crypto seeded signature fixture` with context
  `baseline` and `extraEntropy: false`.

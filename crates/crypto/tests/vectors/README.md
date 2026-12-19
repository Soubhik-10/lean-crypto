# Signature fixtures

The binary files contain raw, concatenated fields. The tests specify byte counts.
NIST cases use the external pure-mode interface in the
[ACVP sample data](https://github.com/usnistgov/ACVP-Server/tree/c719d09ba78c58c8a2083f0967c23fafb2e088bc/gen-val/json-files)
at revision `c719d09`, from `internalProjection.json`.

* `ml-dsa-44.bin` is ML-DSA-sigVer-FIPS204 case 3, with
  `pk || signature || context || message`.

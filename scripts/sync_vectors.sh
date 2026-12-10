#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
revision=f0e952ad405402a2b092b39ba744c1efa8481ded
destination="$root/crates/lean-sphincs/tests/vectors"
temporary=$(mktemp -d)
trap 'rm -f "$temporary/known_answer.hex" "$temporary/known_answer_rejects.hex"; rmdir "$temporary"' EXIT HUP INT TERM
for name in known_answer.hex known_answer_rejects.hex; do
    curl --fail --location --silent --show-error \
        "https://raw.githubusercontent.com/leanEthereum/leanVM/$revision/crates/lean_sphincs/tests/lean_sphincs/$name" \
        --output "$temporary/$name"
done
(cd "$temporary" && sha256sum -c "$destination/LEANVM_SHA256SUMS")
for name in known_answer.hex known_answer_rejects.hex; do
    cp "$temporary/$name" "$destination/$name"
done

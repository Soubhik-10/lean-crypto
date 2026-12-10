#!/bin/sh
set -eu
root=$(CDPATH= cd -- "$(dirname -- "$0")/.." && pwd)
revision=c61a17c4349fc810cb3715cf6d7ae71a871da365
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

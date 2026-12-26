//! Compile a downstream caller with registry types and no dependency patches.

use alloy_primitives::{B256, FixedBytes};

pub fn public_types(
    seed: B256,
    key: FixedBytes<40>,
    message: FixedBytes<40>,
    signature: FixedBytes<6772>,
    aggregate_key: FixedBytes<36>,
    aggregate_message: FixedBytes<36>,
) {
    let _: lean_sphincs::B256 = seed;
    let _: lean_aggregation::B256 = seed;
    let _: lean_verifier::B256 = seed;
    let _: lean_sphincs::PublicKey = key;
    let _: lean_sphincs::Message = message;
    let _: lean_sphincs::Signature = signature;
    let _: lean_sphincs::v160::Signature = signature;
    let _ = lean_sphincs::verify(&key, &message, signature.as_slice());
    let _ = lean_aggregation::Claims::new([(aggregate_key, aggregate_message)]);
    let _ = lean_verifier::AggregateClaims {
        lean_sphincs: vec![(aggregate_key, aggregate_message)],
        ..Default::default()
    };
}

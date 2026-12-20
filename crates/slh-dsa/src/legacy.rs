// Retained only for parameter sets still using the previous backend.
use slh_dsa::{ParameterSet, SigningKey, VerifyingKey};

pub(crate) fn public_root<P: ParameterSet>(
    seed: &[u8],
    prf: &[u8],
    pk_seed: &[u8],
    root: &mut [u8],
) {
    let key = SigningKey::<P>::slh_keygen_internal(seed, prf, pk_seed);
    let public = key.as_ref().to_bytes();
    root.copy_from_slice(&public[pk_seed.len()..]);
}

pub(crate) fn sign<P: ParameterSet>(
    sk: &[u8],
    message: &[u8],
    context: &[u8],
    randomness: Option<&[u8]>,
    output: &mut [u8],
) -> bool {
    let Ok(sk) = SigningKey::<P>::try_from(sk) else {
        return false;
    };
    let Ok(signature) = sk.try_sign_with_context(message, context, randomness) else {
        return false;
    };
    output.copy_from_slice(&signature.to_bytes());
    true
}

pub(crate) fn verify<P: ParameterSet>(
    pk: &[u8],
    message: &[u8],
    context: &[u8],
    signature: &[u8],
) -> bool {
    if context.len() > 255 {
        return false;
    }
    let Ok(key) = VerifyingKey::<P>::try_from(pk) else {
        return false;
    };
    let Ok(signature) = slh_dsa::Signature::<P>::try_from(signature) else {
        return false;
    };
    key.try_verify_with_context(message, context, &signature)
        .is_ok()
}

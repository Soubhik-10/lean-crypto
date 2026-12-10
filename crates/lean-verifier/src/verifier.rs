//! Prepared fixed-program aggregate verification without the prover or compiler.

use crate::{
    AggregateClaims, AggregateProof, Message, PROGRAM_IV, PROGRAM_WORDS, PublicKey, VerifyError, vm,
};
use alloy_primitives::Keccak256;

/// Prepared verifier for the pinned aggregate program.
///
/// Preparation validates the supplied program against [`PROGRAM_IV`] before
/// allocating the sparse evaluation tables. The context retains no prover,
/// compiler, thread pool or copy of the original stacked bytecode. Reuse it
/// across proofs. Verification takes shared references and does not mutate it.
#[derive(Debug)]
pub struct Verifier {
    bytecode: vm::Bytecode,
}

impl Verifier {
    /// Checks and prepares the exact pinned program's stacked u64 bytecode.
    ///
    /// The program can come from an untrusted source: its length and fingerprint
    /// must match the pinned profile. Words use the reference's LSB-first table
    /// order; deserialize stored words as little-endian u64s. Returns
    /// [`VerifyError::Program`] for a different program, before preparing tables.
    pub fn new(stacked_bytecode: &[u64]) -> Result<Self, VerifyError> {
        if stacked_bytecode.len() != PROGRAM_WORDS {
            return Err(VerifyError::Program);
        }
        let bytecode = vm::Bytecode::new(stacked_bytecode, Some(PROGRAM_IV))
            .map_err(|_| VerifyError::Program)?;
        Ok(Self { bytecode })
    }

    /// Verifies the full aggregate against exactly the expected public claims.
    ///
    /// Includes strict claim order, both scheme-list digests, the optional DA
    /// binding, fixed program/transcript identity, deferred bytecode evaluation,
    /// and every VM, Merkle, sumcheck, GKR, grinding and WHIR check. There is no
    /// unchecked replay mode. Callers must bound untrusted claim counts and proof
    /// bytes before preparing inputs; this library does not impose network policy.
    pub fn verify(
        &self,
        claims: &AggregateClaims,
        proof: &AggregateProof,
    ) -> Result<(), VerifyError> {
        if !claims.is_sorted() {
            return Err(VerifyError::Claims);
        }
        let mut statement = Keccak256::new();
        statement.update(self.bytecode.fiat_shamir_iv());
        for (list, xmss) in [(&claims.lean_xmss, true), (&claims.lean_sphincs, false)] {
            let mut hash = Keccak256::new();
            for (key, message) in list {
                hash.update(claim_digest(key, message, xmss));
            }
            statement.update(hash.finalize());
        }
        statement.update(vm::da::digest(claims.da_commitment.map(|root| root.0)));
        for coordinate in proof.point.iter().chain(core::iter::once(&proof.value)) {
            statement.update(coordinate.c0.to_le_bytes());
            statement.update(coordinate.c1.to_le_bytes());
        }
        let public_input = statement.finalize();
        vm::verify_execution(&self.bytecode, &public_input.0, &proof.execution)
            .map_err(|_| VerifyError::Proof)?;
        let value = self
            .bytecode
            .evaluate(&proof.point)
            .map_err(|_| VerifyError::Proof)?;
        if value != proof.value {
            return Err(VerifyError::Proof);
        }
        Ok(())
    }
}

// The guest commits each claim as eight field cells, then hashes their digests in list order.
fn claim_digest(key: &PublicKey, message: &Message, xmss: bool) -> alloy_primitives::B256 {
    let (seed, root, context, first): (&[u8], &[u8], &[u8], [usize; 6]) = if xmss {
        (
            &key[18..],
            &key[..18],
            b"leanXMSS:n18:h32:w4v72T147",
            [2, 4, 6, 10, 12, 14],
        )
    } else {
        (
            &key[..18],
            &key[18..],
            b"leanSPHINCS:n18:h5.5.18:k16a10w16v36T340",
            [2, 4, 6, 12, 14, 16],
        )
    };
    let mut block = [0; 136];
    block[18..36].copy_from_slice(seed);
    block[36..54].copy_from_slice(root);
    block[55] = context.len() as u8;
    block[56..56 + context.len()].copy_from_slice(context);
    let start = 56 + context.len();
    block[start..start + 36].copy_from_slice(message.as_slice());
    let length = start + 36 + if xmss { 4 } else { 0 };
    block[length] = 1;
    block[135] = 0x80;
    let mut cells = [0; 128];
    cells[8..26].copy_from_slice(seed);
    for (cell, lane) in first.into_iter().enumerate() {
        let source = 8 * lane;
        let length = (136 - source).min(16);
        cells[32 + 16 * cell..32 + 16 * cell + length]
            .copy_from_slice(&block[source..source + length]);
    }
    alloy_primitives::keccak256_uncached(cells)
}

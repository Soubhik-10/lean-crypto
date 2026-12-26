//! The pinned aggregate proof: fixed deferred claim followed by VM proof bytes.

use crate::{DEFERRED_BYTES, VerifyError, vm};
use alloc::vec::Vec;

/// A decoded aggregate. Decoding does not verify the proof or its expected claims.
#[derive(Clone, Debug)]
pub struct AggregateProof {
    pub(crate) point: Vec<vm::E>,
    pub(crate) value: vm::E,
    pub(crate) execution: Vec<u8>,
}

impl AggregateProof {
    /// Reads the fixed deferred point and value, then the remaining VM proof.
    /// Call [`crate::Verifier::verify`] to authenticate the complete encoding.
    pub fn from_bytes(bytes: &[u8]) -> Result<Self, VerifyError> {
        let (claim, execution) = bytes
            .split_at_checked(DEFERRED_BYTES)
            .ok_or(VerifyError::Encoding)?;
        let field = |limbs: &[[u8; 8]; 3]| {
            let [a, b, c] = limbs.map(u64::from_le_bytes);
            vm::E::new(a, b, c)
        };
        let (value, point) = claim
            .as_chunks::<8>()
            .0
            .as_chunks::<3>()
            .0
            .split_last()
            .unwrap();
        Ok(Self {
            point: point.iter().map(field).collect(),
            value: field(value),
            execution: execution.to_vec(),
        })
    }

    /// Serializes the deferred claim and VM proof without claims or a version tag.
    pub fn to_bytes(&self) -> Vec<u8> {
        let mut bytes = Vec::with_capacity(DEFERRED_BYTES + self.execution.len());
        for value in self.point.iter().chain(core::iter::once(&self.value)) {
            bytes.extend(value.to_bytes());
        }
        bytes.extend_from_slice(&self.execution);
        bytes
    }
}

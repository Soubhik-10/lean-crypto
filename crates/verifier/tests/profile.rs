//! Pin the fixed aggregation program against the executable reference.

use lean_verifier::{
    BYTECODE_VARIABLES, DEFERRED_BYTES, PROGRAM_IV, PROGRAM_WORDS, Verifier, VerifyError,
};

#[test]
fn profile_matches_reference() {
    assert_eq!(lean_vm::PROTOCOL_VERSION, 13);
    let guest = reference_aggregation::unified_guest();
    assert_eq!(guest.stacked_bytecode().len(), PROGRAM_WORDS);
    assert_eq!(guest.bytecode().fiat_shamir_iv(), PROGRAM_IV);
    assert_eq!(
        guest.stacked_bytecode().len().ilog2() as usize,
        BYTECODE_VARIABLES
    );
    assert_eq!(guest.stacked_bytecode()[0], 0);
    let header = [0; DEFERRED_BYTES];
    assert!(lean_vm::AggregateProof::from_bytes(&header).is_some());
    assert!(lean_vm::AggregateProof::from_bytes(&header[1..]).is_none());
    Verifier::new(guest.stacked_bytecode()).unwrap();
}

#[test]
fn other_well_formed_programs_are_rejected() {
    let mut program = reference_aggregation::unified_guest()
        .stacked_bytecode()
        .to_vec();
    assert!(matches!(Verifier::new(&[]), Err(VerifyError::Program)));
    assert!(matches!(
        Verifier::new(&program[..PROGRAM_WORDS - 1]),
        Err(VerifyError::Program)
    ));
    // An operand change keeps a valid ISA encoding, but changes the trusted program.
    let instructions = PROGRAM_WORDS >> reference_verifier::layout::BUS_BITS;
    program[4 * instructions] ^= 1;
    let different = reference_verifier::Bytecode::new(&program).unwrap();
    assert_ne!(different.fiat_shamir_iv(), PROGRAM_IV);
    assert!(matches!(Verifier::new(&program), Err(VerifyError::Program)));
}

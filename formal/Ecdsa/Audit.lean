import LeanCrypto.Audit

open Lean

private def audit : CoreM Unit := do
  let required : List Name := [
    `Ecdsa.Signing.projection, `Ecdsa.Signing.coordinates, `Ecdsa.Signing.constructed,
    `Ecdsa.Signing.import_iff, `Ecdsa.Signing.high_mask, `Ecdsa.Signing.generated,
    `Ecdsa.Signing.key_codec, `Ecdsa.Signing.projected, `Ecdsa.Signing.witness, `Ecdsa.Signing.raw_codec,
    `Ecdsa.Signing.draws, `Ecdsa.Signing.serialized,
    `Ecdsa.Signing.accepted, `Ecdsa.Signing.p384, `Ecdsa.Signing.p521,
    `Ecdsa.raw_accept, `Ecdsa.Wire.sign_padding, `Ecdsa.Wire.writer_bound, `Ecdsa.Wire.der_iff,
    `Ecdsa.Wire.signature_iff, `Ecdsa.Wire.both_encodings,
    `Ecdsa.Wire.candidate_square, `Ecdsa.Wire.parity_guard, `Ecdsa.Wire.decompress_iff,
    `Ecdsa.Wire.sec1_head, `Ecdsa.Wire.sec1_roundtrip, `Ecdsa.Wire.sec1_iff,
    `Ecdsa.P384.sec1_accept, `Ecdsa.P384.signature_accept, `Ecdsa.P521.sec1_accept,
    `Ecdsa.P521.signature_accept, `Ecdsa.P521.unused_bits,
    `Ecdsa.der_accept, `Ecdsa.der_roundtrip, `Ecdsa.both_s, `Ecdsa.sec1_reject, `Ecdsa.codec,
    `Ecdsa.carry, `Ecdsa.borrow, `Ecdsa.mac, `Ecdsa.once, `Ecdsa.finish_correct,
    `Ecdsa.redc, `Ecdsa.square_correct, `Ecdsa.signature_x, `Ecdsa.key_valid,
    `Ecdsa.sign_errors, `Ecdsa.retry, `Ecdsa.accept, `Ecdsa.roundtrip,
    `Ecdsa.Nonce.sizes, `Ecdsa.Nonce.shift_loop, `Ecdsa.Nonce.truncation,
    `Ecdsa.Nonce.digest_scalar, `Ecdsa.Nonce.verify_trait, `Ecdsa.Nonce.fixed, `Ecdsa.Nonce.message,
    `Ecdsa.Nonce.hmac_eq, `Ecdsa.Nonce.key_width, `Ecdsa.Nonce.change_eq, `Ecdsa.Nonce.fill_blocks,
    `Ecdsa.Nonce.fill_next_k, `Ecdsa.Nonce.reject_candidate, `Ecdsa.Nonce.sign_step,
    `Ecdsa.Nonce.stable, `Ecdsa.Nonce.arguments, `Ecdsa.Nonce.guards, `Ecdsa.Nonce.hedged,
    `Ecdsa.Nonce.fixed_sign, `Ecdsa.Nonce.message_sign, `Ecdsa.Nonce.p384, `Ecdsa.Nonce.p521,
    `Ecdsa.add_affine, `Ecdsa.double_affine, `Ecdsa.double_infinity, `Ecdsa.addition_flags,
    `Ecdsa.to_affine, `Ecdsa.scaled_x, `Ecdsa.finite_flags,
    `Ecdsa.comb_columns, `Ecdsa.mul_generator, `Ecdsa.odd_window, `Ecdsa.odd_multiple,
    `Ecdsa.exceptional_add, `Ecdsa.generated, `Ecdsa.invalid, `Ecdsa.mont_finish,
    `Ecdsa.mont_cancel, `Ecdsa.mont_invariant, `Ecdsa.mont_radix_unit, `Ecdsa.mont_mul,
    `Ecdsa.mont_buffer, `Ecdsa.mont_strip, `Ecdsa.mont_to, `Ecdsa.mont_from,
    `Ecdsa.mont_product, `Ecdsa.mont_table, `Ecdsa.mont_squares, `Ecdsa.mont_power,
    `Ecdsa.mont_inverse, `Ecdsa.P384.inverse, `Ecdsa.P384.montgomery,
    `Ecdsa.Indexed.indices, `Ecdsa.Indexed.pair_bounds, `Ecdsa.Indexed.add_words,
    `Ecdsa.Indexed.borrow_words, `Ecdsa.Indexed.sub_words,
    `Ecdsa.Indexed.write_fits, `Ecdsa.Indexed.write_carry, `Ecdsa.Indexed.scan_eq,
    `Ecdsa.Indexed.scan_bounds, `Ecdsa.Indexed.row_eq, `Ecdsa.Indexed.partial_product,
    `Ecdsa.Indexed.product, `Ecdsa.Indexed.cross_terms, `Ecdsa.Indexed.twice_eq,
    `Ecdsa.Indexed.squares_eq, `Ecdsa.Indexed.square_buffer, `Ecdsa.Indexed.propagation,
    `Ecdsa.Indexed.reduce_eq, `Ecdsa.Indexed.mul_eq, `Ecdsa.Indexed.square_eq,
    `Ecdsa.Indexed.add_eq, `Ecdsa.Indexed.sub_eq, `Ecdsa.Indexed.shift_eq, `Ecdsa.Indexed.conversions,
    `Ecdsa.Indexed.fermat, `Ecdsa.Indexed.window_eq, `Ecdsa.Indexed.digits_eq,
    `Ecdsa.Indexed.schedule, `Ecdsa.Indexed.pow_eq, `Ecdsa.P384.moduli,
    `Ecdsa.P384.arithmetic, `Ecdsa.P384.convert, `Ecdsa.P384.inversion_digits, `Ecdsa.P384.invert,
    `Ecdsa.P384.widths, `Ecdsa.P384.parameters, `Ecdsa.P384.source,
    `Ecdsa.P384.inputs, `Ecdsa.P384.digest, `Ecdsa.P384.projective,
    `Ecdsa.Window.step, `Ecdsa.Window.run_correct, `Ecdsa.Window.mul_add_public,
    `Ecdsa.Tables.Group.sum, `Ecdsa.Tables.Group.twice, `Ecdsa.Tables.Group.branch_add,
    `Ecdsa.Tables.Group.odd_entry, `Ecdsa.Tables.Group.joint_eq, `Ecdsa.Tables.window_eq,
    `Ecdsa.Tables.bit_eq, `Ecdsa.Tables.comb_digit, `Ecdsa.Tables.odd_index, `Ecdsa.Tables.chain_eq,
    `Ecdsa.Tables.entries, `Ecdsa.Tables.cancel_scale, `Ecdsa.Tables.hasX_iff, `Ecdsa.Tables.verify_iff,
    `Ecdsa.source_schedule, `Ecdsa.P384.certificate, `Ecdsa.P384.reads, `Ecdsa.P384.fixed_base,
    `Ecdsa.P384.verify_digest, `Ecdsa.P521.certificate, `Ecdsa.P521.reads, `Ecdsa.P521.fixed_base,
    `Ecdsa.P521.verify_digest,
    `Ecdsa.P521.public_multiplication, `Ecdsa.P521.widths, `Ecdsa.P521.parameters, `Ecdsa.P521.source, `Ecdsa.P521.inputs,
    `Ecdsa.P521.digest, `Ecdsa.P521.projective, `Ecdsa.P521.montgomery, `Ecdsa.P521.high_bits,
    `Ecdsa.P521.low_eq, `Ecdsa.P521.high_word, `Ecdsa.P521.high_eq,
    `Ecdsa.P521.field_fold, `Ecdsa.P521.field_mul, `Ecdsa.P521.field_square,
    `Ecdsa.P521.field_convert, `Ecdsa.P521.scalar_modulus, `Ecdsa.P521.scalar_mul,
    `Ecdsa.P521.scalar_convert, `Ecdsa.P521.table, `Ecdsa.P521.field_power,
    `Ecdsa.P521.digits_521, `Ecdsa.P521.field_inverse, `Ecdsa.P521.scalar_inverse,
    `Ecdsa.P521.mask, `Ecdsa.P521.fold, `Ecdsa.P521.product, `Ecdsa.P521.square_field,
    `Ecdsa.P521.split_product, `Ecdsa.P521.inverse, `Ecdsa.P521.repeated_square,
    `Ecdsa.P521.sqrt_candidate, `Ecdsa.P521.sqrt_exponent, `Ecdsa.P521.parity]
  let count ← LeanCrypto.audit [`Ecdsa] required
  IO.println s!"{required.length} ECDSA theorems required, {count} declarations audited"

def main : IO Unit := do
  initSearchPath (← findSysroot)
  let modules := #[`Ecdsa.Signing, `Ecdsa.P384, `Ecdsa.P384Arithmetic,
                   `Ecdsa.P521Arithmetic, `Ecdsa.PointCurves, `LeanCrypto.Audit]
  let env ← importModules (modules.map fun name => { module := name }) {}
  audit.toIO' { fileName := "Ecdsa/Audit.lean", fileMap := default } { env }

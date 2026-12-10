module
public import RustCrypto.Verification.Message.Bridge
public import Implementation.Algorithms
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.MessageHashBridge
open RustCrypto.AddressBridge

def keySeed (key : Aeneas.Std.Array U8 36#usize) : Aeneas.Std.Array U8 18#usize :=
  Aeneas.Std.Array.from (key.val.take 18) (by simp)

def keyRoot (key : Aeneas.Std.Array U8 36#usize) : Aeneas.Std.Array U8 18#usize :=
  Aeneas.Std.Array.from (key.val.drop 18) (by simp)

theorem public_key_parts (key : Aeneas.Std.Array U8 36#usize) :
    key.val = (keySeed key).val ++ (keyRoot key).val := by
  simpa only [keySeed, keyRoot, Aeneas.Std.Array.from_val] using (List.take_append_drop 18 key.val).symm

def digestInput (key message : Aeneas.Std.Array U8 36#usize) (rho : Aeneas.Std.Array U8 18#usize) :=
  Sphincs.Verification.messageDigestInput (asBits rho) (asBits (keySeed key)) (asBits (keyRoot key)) (asMessage message)

theorem message_input (key message : Aeneas.Std.Array U8 36#usize) (rho : Aeneas.Std.Array U8 18#usize) :
    (rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val).map
      (fun b => UInt8.ofBitVec b.bv) = digestInput key message rho := by
  unfold digestInput Sphincs.Verification.messageDigestInput
  have hb (x : Aeneas.Std.Array U8 18#usize) : HashSig.littleEndianBytes 18 (asBits x) = (native x).toList := asBits_bytes x
  rw [← framed_message, hb, hb, hb,
    public_key_parts key]
  simp only [List.map_append, native_list, List.append_assoc]

/-- The two production calls use X and X ++ [1], in order, and contribute 32 and 7 bytes. -/
@[step] theorem message_digest_keccak_spec (key message : Aeneas.Std.Array U8 36#usize)
    (rho : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest key message rho ⦃ out =>
      let x := digestInput key message rho
      (native out).toList = (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨x.toArray⟩).toList ++
        (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨(x ++ [1]).toArray⟩).toList.take 7 ⦄ := by
  apply WP.spec_mono (RustCrypto.message_digest_spec key message rho)
  intro out hout
  let input := rho.val ++ key.val ++ [0#u8,40#u8] ++ lean_sphincs.params.CONTEXT.val ++ message.val
  change out.val = (digest input).val ++ (digest (input ++ [1#u8])).val.take 7 at hout
  have h := message_input key message rho
  change input.map (fun b => UInt8.ofBitVec b.bv) = _ at h
  have pack (xs : List U8) : RustCrypto.bytes xs = ⟨(xs.map (fun b => UInt8.ofBitVec b.bv)).toArray⟩ := by
    simp [RustCrypto.bytes, ByteBridge.byte_native_eq]
  rw [native_list, hout, List.map_append, List.map_take, ByteBridge.digest_native, ByteBridge.digest_native]
  simp only [pack, List.map_append, h, List.map_cons, List.map_nil]
  rfl

private theorem packed_words (a b : BitVec n) (w : Nat) :
    BitVec.ofNat w (a.toNat + b.toNat * 2^n) = (b ++ a).setWidth w := by
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, BitVec.toNat_setWidth, BitVec.toNat_append_eq_mul_add, Nat.add_comm]

private theorem sum_two (g : Fin 2 → Nat) : (List.ofFn g).sum = g 0 + g 1 := by
  simp only [List.ofFn_succ, List.ofFn_zero, List.sum_cons, List.sum_nil, Nat.add_zero]
  rfl

private theorem digest_pair (f : Sphincs.DigestCall → HashSig.HashOutput) :
    Sphincs.truncateMessageDigest f = ((f 1 ++ f 0).setWidth 312) := by
  let g : Fin 2 → BitVec 256 := f
  change BitVec.ofNat 312 ((List.ofFn fun i : Fin 2 => (g i).toNat * 2^(256*i.val)).sum) = _
  rw [sum_two]
  have e0 : (0 : Fin 2).val = 0 := rfl
  have e1 : (1 : Fin 2).val = 1 := rfl
  simp only [e0, e1, Nat.mul_zero, Nat.pow_zero, Nat.mul_one]
  exact packed_words (g 0) (g 1) 312

private theorem append_bytes (a b : BitVec 256) :
    HashSig.littleEndianBytes 39 ((b ++ a).setWidth 312) =
      HashSig.littleEndianBytes 32 a ++ (HashSig.littleEndianBytes 32 b).take 7 := by
  apply List.ext_getElem
  · simp [HashSig.littleEndianBytes]
  · intro i hi hj
    have h39 : i < 39 := by simpa [HashSig.littleEndianBytes] using hi
    by_cases h32 : i < 32
    · rw [List.getElem_append_left (by simpa [HashSig.littleEndianBytes] using h32)]
      simp only [HashSig.littleEndianBytes, List.getElem_ofFn]
      apply UInt8.toBitVec_inj.1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      change (((b ++ a).setWidth 312).extractLsb' (8*i) 8).getLsbD j =
        (a.extractLsb' (8*i) 8).getLsbD j
      have hp : 8*i+j < 256 := by omega
      have hb : 8*i+j < 312 := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, hp, hb, decide_true, Bool.true_and, ite_true]
    · rw [List.getElem_append_right (by simpa [HashSig.littleEndianBytes] using (Nat.le_of_not_lt h32))]
      simp only [List.getElem_take, HashSig.littleEndianBytes, List.getElem_ofFn, List.length_ofFn]
      apply UInt8.toBitVec_inj.1
      apply BitVec.eq_of_getLsbD_eq
      intro j hj
      change (((b ++ a).setWidth 312).extractLsb' (8*i) 8).getLsbD j =
        (b.extractLsb' (8*(i-32)) 8).getLsbD j
      have hp : ¬ 8*i+j < 256 := by omega
      have hb : 8*i+j < 312 := by omega
      have he : 8*i+j-256 = 8*(i-32)+j := by omega
      simp only [BitVec.getLsbD_extractLsb', BitVec.getLsbD_setWidth, BitVec.getLsbD_append, hj, hp, hb, decide_true, Bool.true_and, ite_false, he]

theorem digest_pair_bytes (f : Sphincs.DigestCall → HashSig.HashOutput) :
    HashSig.littleEndianBytes 39 (Sphincs.truncateMessageDigest f) =
      HashSig.littleEndianBytes 32 (f 0) ++ (HashSig.littleEndianBytes 32 (f 1)).take 7 := by
  rw [digest_pair]
  exact append_bytes _ _

private theorem hash_output_bytes (data : List UInt8) :
    HashSig.littleEndianBytes 32 (HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 data) =
      (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨data.toArray⟩).toList := by
  have hl : (LeanVM.Protocol.KeccakHash.digestBytes (LeanVM.Protocol.KeccakHash.keccak256 data)).length = 32 := by
    rw [← Batching.KeccakModel.keccak256_bytes]
    exact (EthLib.Cryptography.Hash.Keccak.keccak256 ⟨data.toArray⟩).length_toList
  rw [Batching.KeccakModel.keccak256_bytes]
  exact HashSig.littleEndianBytes_ofLittleEndianBytes hl

/-- Both source hash calls and their 39-byte truncation implement the release's complete H_msg. -/
@[step] theorem message_digest_statement_spec (key message : Aeneas.Std.Array U8 36#usize)
    (rho : Aeneas.Std.Array U8 18#usize) :
    lean_sphincs.hash.message_digest key message rho ⦃ out => asBits out =
      Sphincs.Verification.messageDigest (m := Id) LeanVM.Semantics.keccakF1600
        ⟨asBits (keySeed key), asBits (keyRoot key)⟩ (asBits rho) (asMessage message) ⦄ := by
  apply WP.spec_mono (message_digest_keccak_spec key message rho)
  intro out hout
  let x := digestInput key message rho
  let calls := Sphincs.Verification.messageDigestCall (m := Id) LeanVM.Semantics.keccakF1600
    (asBits rho) (asBits (keySeed key)) (asBits (keyRoot key)) (asMessage message)
  have h0 : calls 0 = HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 x := by
    change HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 (x ++ []) = _
    rw [List.append_nil]
  have h1 : calls 1 = HashSig.OverPermutation.keccakHash (m := Id) LeanVM.Semantics.keccakF1600 (x ++ [1]) := rfl
  have hbytes : HashSig.littleEndianBytes 39 (Sphincs.truncateMessageDigest calls) = (native out).toList := by
    rw [digest_pair_bytes, h0, h1, hash_output_bytes, hash_output_bytes]
    exact hout.symm
  change HashSig.ofLittleEndianBytes 39 (native out).toList =
    Sphincs.truncateMessageDigest (HashSig.OverPermutation.sequenceFin (m := Id) calls)
  rw [Implementation.sequenceFin_id, ← hbytes]
  exact HashSig.ofLittleEndianBytes_littleEndianBytes 39 _

end RustCrypto.MessageHashBridge

module
public import RustCrypto.Signing.Bytes
public import RustCrypto.Common.BigEndian
public import RustCrypto.Verification.Message.Full
public import RustCrypto.Verification.Message.IndexMachine
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.Randomizer
open RustCrypto.BigEndian RustCrypto.AddressBridge

private theorem bump_last (xs : Sphincs.Bytes) (b : UInt8) :
    Sphincs.bigEndian (xs.length+1) (Sphincs.toNat (xs ++ [b]) + 1) =
      (if b.toNat = 255 then Sphincs.bigEndian xs.length (Sphincs.toNat xs+1) else xs) ++
      [b + 1] := by
  have h : Sphincs.toNat (xs ++ [b]) = 256 * Sphincs.toNat xs + b.toNat := by
    simp [Sphincs.toNat,List.foldl_append]
  rw [h,bigEndian_succ]
  have hb := b.toNat_lt
  split <;> rename_i he
  · have hdiv : (256 * Sphincs.toNat xs + b.toNat + 1) / 256 = Sphincs.toNat xs + 1 := by omega
    rw [hdiv]
    congr 2
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add]
  · have hdiv : (256 * Sphincs.toNat xs + b.toNat + 1) / 256 = Sphincs.toNat xs := by omega
    rw [hdiv,bigEndian_toNat]
    congr 2
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add]

local notation "Node" => Aeneas.Std.Array U8 18#usize

private def bumpAt (xs : Sphincs.Bytes) (i : Nat) : Sphincs.Bytes :=
  Sphincs.bigEndian i (Sphincs.toNat (xs.take i) + 1) ++ xs.drop i

private theorem bumpAt_succ (xs : Sphincs.Bytes) (i : Nat) (hi : i < xs.length) :
    bumpAt xs (i+1) =
      if xs[i].toNat = 255 then bumpAt (xs.set i (xs[i]+1)) i else xs.set i (xs[i]+1) := by
  have hl : (xs.take i).length = i := by simp; omega
  have limb := bump_last (xs.take i) xs[i]
  rw [hl] at limb
  rw [bumpAt,List.take_succ_eq_append_getElem hi,limb,List.set_eq_take_append_cons_drop,ite_eq_left hi]
  split <;> rename_i h
  · simp [bumpAt,hl,List.append_assoc]
  · simp [List.append_assoc]

private theorem read_byte {n : Usize} (a : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    core.array.Array.index (core.ops.index.IndexSlice (core.slice.index.SliceIndexUsizeSlice U8)) a i
      ⦃ b => b = a.val[i.val]! ⦄ := by
  unfold core.array.Array.index
  simp only [core.ops.index.IndexSlice, core.slice.index.Slice.index,
    core.slice.index.SliceIndexUsizeSlice]
  step*
  simp_all [Aeneas.Std.Array.to_slice,getElem!_pos]

private theorem next_body (rho : Node) (i : Usize) (hi : i.val ≤ 18) :
    lean_sphincs.signing.next_randomizer_loop.body rho i ⦃ out =>
      match out with
      | .done r => (native r).toList = bumpAt (native rho).toList i.val
      | .cont (r,j) => j.val < i.val ∧ bumpAt (native r).toList j.val = bumpAt (native rho).toList i.val ⦄ := by
  unfold lean_sphincs.signing.next_randomizer_loop.body
  split <;> rename_i hr
  · step as ⟨j,hj⟩
    have hj' : i.val = j.val+1 := by scalar_tac
    have hjlt : j.val < rho.val.length := by simp; omega
    simp only [alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
      lean_sphincs.core.ops.index.IndexArray,Aeneas.Std.core.ops.index.IndexArray,
      alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndexMut.index_mut,
      lean_sphincs.core.ops.index.IndexMutArray,Aeneas.Std.core.ops.index.IndexMutArray]
    step with read_byte as ⟨b,hb⟩
    simp only [lift,bind_ok]
    let c := core.num.U8.wrapping_add b 1#u8
    step with SigningBytes.write_byte as ⟨_,back,hback⟩
    step with read_byte as ⟨v,hv⟩
    change v = (back c).val[j.val]! at hv
    have hvc : v = c := by rw [hv,hback,getElem!_pos _ _ (by simpa using hjlt)]; simp
    let xs := (native rho).toList
    have hx : j.val < xs.length := by simp [xs]; omega
    have hb' : xs[j.val] = UInt8.ofBitVec b.bv := by rw [hb,getElem!_pos rho.val j.val hjlt]; simp [xs,native_list]
    have hc : UInt8.ofBitVec c.bv = xs[j.val]+1 := by rw [hb']; rfl
    have hbytes : (native (back c)).toList = xs.set j.val (xs[j.val]+1) := by
      rw [← hc]; simp only [xs,native_list,hback,List.map_set]
    have hv' : v = 0#u8 ↔ xs[j.val].toNat = 255 := by
      rw [hb',hvc]
      change c = 0#u8 ↔ b.val = 255
      have hval : c.val = (b.val+1)%256 := by norm_num [c,core.num.U8.wrapping_add_val_eq,U8.size,U8.numBits,UScalar.size,UScalarTy.numBits]
      have hbound : b.val < 256 := b.bv.isLt
      constructor
      · intro hz; rw [hz] at hval; change 0 = _ at hval; omega
      · intro hz; apply UScalar.eq_of_val_eq; rw [hval,hz]; decide
    rw [hj',bumpAt_succ xs j.val hx]
    split <;> rename_i htest
    · have hne : v ≠ 0#u8 := by simpa using htest
      simpa [hne,hv'.not.mp hne] using hbytes
    · have hz : v = 0#u8 := UScalar.eq_of_val_eq (by simpa using htest)
      simp only [WP.spec_ok,ite_eq_left (hv'.mp hz)]
      exact ⟨by omega,congrArg (fun vs => bumpAt vs j.val) hbytes⟩
  · have hi0 : i.val = 0 := by scalar_tac
    simp [hi0,bumpAt,Sphincs.bigEndian]

@[step] theorem next_randomizer_spec (rho : Node) :
    lean_sphincs.signing.next_randomizer rho ⦃ out => (native out).toList =
      Sphincs.bigEndian 18 (Sphincs.toNat (native rho).toList + 1) ⦄ := by
  unfold lean_sphincs.signing.next_randomizer lean_sphincs.signing.next_randomizer_loop
  apply loop.spec_decr_nat (fun s : Node × Usize => s.2.val)
    (fun s => s.2.val ≤ 18 ∧ bumpAt (native s.1).toList s.2.val =
      Sphincs.bigEndian 18 (Sphincs.toNat (native rho).toList + 1))
  · rintro ⟨r,i⟩ ⟨hi,he⟩
    apply WP.spec_mono (next_body r i hi)
    intro out hout
    cases out with
    | done v => exact hout.trans he
    | cont s => exact ⟨⟨Nat.le_trans (Nat.le_of_lt hout.1) hi,hout.2.trans he⟩,hout.1⟩
  · have ht : ((native rho).toList.take 18) = (native rho).toList := List.take_of_length_le (by simp)
    have hd : ((native rho).toList.drop 18) = [] := List.drop_eq_nil_iff.mpr (by simp)
    exact ⟨by simp [lean_sphincs.params.NODE_BYTES],by simp only [lean_sphincs.params.NODE_BYTES,bumpAt,show (18#usize).val = 18 by decide,ht,hd,List.append_nil]⟩

local notation "π" => LeanVM.Semantics.keccakF1600
local notation "Key" => Aeneas.Std.Array U8 36#usize
local notation "Digest" => Aeneas.Std.Array U8 32#usize
private abbrev Candidate := Node × Digest × U64

private def candidate (t : Candidate) : Sphincs.Bytes × Nat × List Nat :=
  ((native t.1).toList,t.2.2.val,(Implementation.digestFields (native t.2.1).toList).2)

private def valid (r : Option Candidate) : Prop :=
  ∀ t, r = some t → t.2.2.val < 2^20 ∧ t.2.2.val = (Implementation.digestFields (native t.2.1).toList).1

private theorem kept (idx : Nat) (hi : idx < 2^28) :
    (Sphincs.position idx Sphincs.topLayer).2 < 2^10 ↔ idx < 2^20 := by
  change idx / 1024 % 262144 < 1024 ↔ idx < 1048576
  omega

private theorem next_value (rho out : Node)
    (h : (native out).toList = Sphincs.bigEndian 18 (Sphincs.toNat (native rho).toList + 1)) :
    Sphincs.toNat (native out).toList = (Sphincs.toNat (native rho).toList + 1) % 2^(8*Sphincs.valueBytes) := by
  rw [h,← bigEndian_mod _ 18 18 (by decide),toNat_bigEndian _ _ (Nat.mod_lt _ (by decide))]
  rfl

private theorem search_body (key message : Key) (sk : Sphincs.SigningKey)
    (hseed : (native (MessageHashBridge.keySeed key)).toList = sk.publicSeed)
    (hroot : (native (MessageHashBridge.keyRoot key)).toList = sk.root) (hheight : sk.keptHeight = 10)
    (rho : Node) (limit attempt : U64) (ha : attempt.val ≤ limit.val) :
    let search := fun (n : Nat) (r : Node) => Sphincs.randomizer (m := Id) π sk
      (MessageHashBridge.asMessage message).bytes.toList n (Sphincs.toNat (native r).toList)
    lean_sphincs.signing.find_randomizer_loop.body key message limit rho attempt ⦃ out =>
      match out with
      | .done r => r.map candidate = search (limit.val-attempt.val) rho ∧ valid r
      | .cont (r,a) => a.val = attempt.val+1 ∧ a.val ≤ limit.val ∧
          search (limit.val-a.val) r = search (limit.val-attempt.val) rho ⦄ := by
  dsimp only
  unfold lean_sphincs.signing.find_randomizer_loop.body
  split <;> rename_i hrun
  · have hlt : attempt.val < limit.val := hrun
    have hsucc : limit.val-attempt.val = (limit.val-(attempt.val+1))+1 := by omega
    step with MessageHashBridge.message_digest_statement_spec as ⟨d,hd⟩
    step with MessageHashBridge.digest_index_spec as ⟨idx,hi⟩
    have hb : idx.val < 2^28 := by
      rw [hi,MessageHashBridge.digest_index_native]
      have := MessageHashBridge.raw_tree_bound d
      have := MessageHashBridge.raw_leaf_bound d
      omega
    have hrho : Sphincs.bigEndian Sphincs.valueBytes (Sphincs.toNat (native rho).toList) = (native rho).toList :=
      by simpa [Sphincs.valueBytes] using bigEndian_toNat (native rho).toList
    rw [hseed,hroot] at hd
    step as ⟨h0,he0⟩
    step as ⟨h1,he1⟩
    have h0' : h0 = 5#u32 := by simpa [lean_sphincs.params.LAYER_HEIGHTS,Aeneas.Std.Array.make] using he0
    have h1' : h1 = 5#u32 := by simpa [lean_sphincs.params.LAYER_HEIGHTS,Aeneas.Std.Array.make] using he1
    rw [h0',h1']
    step as ⟨total,ht⟩
    simp only [lift,bind_ok]
    have hc : (UScalar.cast .U32 lean_sphincs.params.KEPT_HEIGHT).val = 10 := by
      simp [lean_sphincs.params.KEPT_HEIGHT,UScalar.cast_val_eq]
    have hten : total = 10#u32 := by apply UScalar.eq_of_val_eq; scalar_tac
    have hkept : UScalar.cast .U32 lean_sphincs.params.KEPT_HEIGHT = 10#u32 := UScalar.eq_of_val_eq hc
    rw [hten,hkept]
    step as ⟨bits,hb'⟩
    have hbits : bits = 20#u32 := by apply UScalar.eq_of_val_eq; change bits.val = 20; scalar_tac
    rw [hbits]
    step as ⟨shift,hshift⟩
    have hs : shift.val = idx.val / 1048576 := by simpa [Nat.shiftRight_eq_div_pow] using hshift
    have hiff : shift = 0#u64 ↔ idx.val < 2^20 := by
      constructor
      · intro h; rw [h] at hs; change 0 = _ at hs; omega
      · intro h; apply UScalar.eq_of_val_eq; change shift.val = 0; omega
    rw [hsucc,Sphincs.randomizer]
    simp only [hrho,← hd,Bind.bind,Pure.pure,← hi,hheight,kept _ hb]
    split <;> rename_i hbranch
    · have hy := hiff.mp hbranch
      simp only [hy,ite_true,WP.spec_ok,Option.map_some,candidate,valid,Option.some.injEq]
      exact ⟨True.intro,fun t ht => ht ▸ ⟨hy,hi⟩⟩
    · have hn := hiff.not.mp hbranch
      simp only [hn,ite_false]
      step with next_randomizer_spec as ⟨r,hr⟩
      step as ⟨a,ha'⟩
      exact ⟨ha',by omega,by rw [ha',next_value rho r hr]⟩
  · have hstop : limit.val-attempt.val = 0 := by have hn : ¬attempt.val < limit.val := hrun; omega
    simp [hstop,Sphincs.randomizer,valid,Pure.pure]

@[step] theorem find_randomizer_statement_spec (key message : Key) (rho : Node) (limit : U64)
    (sk : Sphincs.SigningKey) (hseed : (native (MessageHashBridge.keySeed key)).toList = sk.publicSeed)
    (hroot : (native (MessageHashBridge.keyRoot key)).toList = sk.root) (hheight : sk.keptHeight = 10) :
    lean_sphincs.signing.find_randomizer key message rho limit ⦃ out =>
      out.map (fun t => ((native t.1).toList,t.2.2.val,(Implementation.digestFields (native t.2.1).toList).2)) =
        Sphincs.randomizer (m := Id) π sk (MessageHashBridge.asMessage message).bytes.toList limit.val
          (Sphincs.toNat (native rho).toList) ∧
      ∀ t, out = some t → t.2.2.val < 2^20 ∧ t.2.2.val = (Implementation.digestFields (native t.2.1).toList).1 ⦄ := by
  let search := fun (n : Nat) (r : Node) => Sphincs.randomizer (m := Id) π sk
    (MessageHashBridge.asMessage message).bytes.toList n (Sphincs.toNat (native r).toList)
  unfold lean_sphincs.signing.find_randomizer lean_sphincs.signing.find_randomizer_loop
  apply loop.spec_decr_nat (fun s : Node × U64 => limit.val-s.2.val)
    (fun s => s.2.val ≤ limit.val ∧ search (limit.val-s.2.val) s.1 = search limit.val rho)
  · rintro ⟨r,a⟩ ⟨hle,hinv⟩
    apply WP.spec_mono (search_body key message sk hseed hroot hheight r limit a hle)
    intro out hout
    cases out with
    | done v => exact ⟨hout.1.trans hinv,hout.2⟩
    | cont s =>
      rcases s with ⟨r',a'⟩
      rcases hout with ⟨ha,hl,hr⟩
      exact ⟨⟨hl,hr.trans hinv⟩,by dsimp only; omega⟩
  · simp [search]

end RustCrypto.Randomizer

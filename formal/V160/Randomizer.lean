module
public import LeanSphincs.Hash
public import LeanSphincs.Index

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.randomizer Spec.digest
set_option maxHeartbeats 1200000

private theorem bigEndian_succ (n x : Nat) :
    Spec.be (n+1) x = Spec.be n (x / 256) ++ [x.toUInt8] := by
  simp only [Spec.be,List.range_succ_eq_map,List.reverse_cons,List.map_append,
    List.map_cons,List.map_nil,← List.map_reverse,List.map_map,pow_zero,Nat.div_one]
  congr 1
  apply List.map_congr_left
  intro i _
  simp [Function.comp,Nat.div_div_eq_div_mul,Nat.pow_succ']

private theorem bigEndian_toNat (xs : Bytes) : Spec.be xs.length (Spec.toNat xs) = xs := by
  suffices ∀ ys : List UInt8, Spec.be ys.reverse.length (Spec.toNat ys.reverse) = ys.reverse by
    simpa using this xs.reverse
  intro ys
  induction ys with
  | nil => rfl
  | cons b rest ih =>
    rw [List.reverse_cons]
    let xs := rest.reverse
    have h : Spec.toNat (xs ++ [b]) = 256 * Spec.toNat xs + b.toNat := by
      simp [Spec.toNat,List.foldl_append]
    have hb := b.toNat_lt
    rw [List.length_append,List.length_singleton,h,bigEndian_succ]
    have hdiv : (256 * Spec.toNat xs + b.toNat) / 256 = Spec.toNat xs := by omega
    rw [hdiv,ih]
    congr 2
    apply UInt8.toNat_inj.mp
    simp

private theorem decode_be (n x : Nat) :
    Spec.toNat (Spec.be n x) = x % 256^n := by
  induction n generalizing x with
  | zero => simp [Spec.be, Spec.toNat, Nat.mod_one]
  | succ n ih =>
    rw [bigEndian_succ]
    have h (xs : Bytes) : Spec.toNat (xs ++ [x.toUInt8]) = 256 * Spec.toNat xs + x%256 := by
      simp [Spec.toNat, List.foldl_append]
    rw [h, ih, Nat.pow_succ', Nat.mod_mul, Nat.add_comm]

private theorem write_byte {n : Usize} (a : Aeneas.Std.Array U8 n) (i : Usize) (h : i.val < n.val) :
    core.array.Array.index_mut (core.ops.index.IndexMutSlice (core.slice.index.SliceIndexUsizeSlice U8)) a i
      ⦃ _ back => ∀ b, (back b).val = a.val.set i.val b ⦄ := by
  unfold core.array.Array.index_mut
  simp only [core.ops.index.IndexMutSlice, core.slice.index.Slice.index_mut,
    core.slice.index.SliceIndexUsizeSlice]
  step*
  simp_all [Aeneas.Std.Array.from_slice, Aeneas.Std.Array.to_slice]

private theorem bump_last (xs : Bytes) (b : UInt8) :
    Spec.be (xs.length+1) (Spec.toNat (xs ++ [b]) + 1) =
      (if b.toNat = 255 then Spec.be xs.length (Spec.toNat xs+1) else xs) ++
      [b + 1] := by
  have h : Spec.toNat (xs ++ [b]) = 256 * Spec.toNat xs + b.toNat := by
    simp [Spec.toNat,List.foldl_append]
  rw [h,bigEndian_succ]
  have hb := b.toNat_lt
  split <;> rename_i he
  · have hdiv : (256 * Spec.toNat xs + b.toNat + 1) / 256 = Spec.toNat xs + 1 := by omega
    rw [hdiv]
    congr 2
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add]
  · have hdiv : (256 * Spec.toNat xs + b.toNat + 1) / 256 = Spec.toNat xs := by omega
    rw [hdiv,bigEndian_toNat]
    congr 2
    apply UInt8.toNat_inj.mp
    simp [UInt8.toNat_add]

local notation "Node" => Aeneas.Std.Array U8 20#usize

private def bumpAt (xs : Bytes) (i : Nat) : Bytes :=
  Spec.be i (Spec.toNat (xs.take i) + 1) ++ xs.drop i

private theorem bumpAt_succ (xs : Bytes) (i : Nat) (hi : i < xs.length) :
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

private theorem next_body (rho : Node) (i : Usize) (hi : i.val ≤ 20) :
    signing.next_randomizer_loop.body rho i ⦃ out =>
      match out with
      | .done r => (native r.val) = bumpAt (native rho.val) i.val
      | .cont (r,j) => j.val < i.val ∧ bumpAt (native r.val) j.val = bumpAt (native rho.val) i.val ⦄ := by
  unfold signing.next_randomizer_loop.body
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
    step with write_byte as ⟨_,back,hback⟩
    step with read_byte as ⟨v,hv⟩
    change v = (back c).val[j.val]! at hv
    have hvc : v = c := by rw [hv,hback,getElem!_pos _ _ (by simpa using hjlt)]; simp
    let xs := (native rho.val)
    have hx : j.val < xs.length := by simp [xs,native]; omega
    have hb' : xs[j.val] = UInt8.ofBitVec b.bv := by rw [hb,getElem!_pos rho.val j.val hjlt]; simp [xs,native]
    have hc : UInt8.ofBitVec c.bv = xs[j.val]+1 := by rw [hb']; rfl
    have hbytes : (native (back c).val) = xs.set j.val (xs[j.val]+1) := by
      rw [← hc]; simp only [xs,native,hback,List.map_set]
    have hv' : v = 0#u8 ↔ xs[j.val].toNat = 255 := by
      rw [hb',hvc]
      change c = 0#u8 ↔ b.val = 255
      have hval : c.val = (b.val+1)%256 := by
        norm_num [c, core.num.U8.wrapping_add_val_eq, U8.size, U8.numBits, UScalar.size, UScalarTy.numBits]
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
    simp [hi0,bumpAt,Spec.be]

@[step] private theorem next_randomizer_spec (rho : Node) :
    signing.next_randomizer rho ⦃ out => (native out.val) =
      Spec.be 20 (Spec.toNat (native rho.val) + 1) ⦄ := by
  unfold signing.next_randomizer signing.next_randomizer_loop
  apply loop.spec_decr_nat (fun s : Node × Usize => s.2.val)
    (fun s => s.2.val ≤ 20 ∧ bumpAt (native s.1.val) s.2.val =
      Spec.be 20 (Spec.toNat (native rho.val) + 1))
  · rintro ⟨r,i⟩ ⟨hi,he⟩
    apply WP.spec_mono (next_body r i hi)
    intro out hout
    cases out with
    | done v => exact hout.trans he
    | cont s => exact ⟨⟨Nat.le_trans (Nat.le_of_lt hout.1) hi,hout.2.trans he⟩,hout.1⟩
  · have ht : ((native rho.val).take 20) = (native rho.val) := List.take_of_length_le (by simp [native])
    have hd : ((native rho.val).drop 20) = [] := List.drop_eq_nil_iff.mpr (by simp [native])
    exact ⟨by simp [params.NODE_BYTES],
      by simp only [params.NODE_BYTES,bumpAt,show (20#usize).val = 20 by decide,ht,hd,List.append_nil]⟩

local notation "Key" => Block 40#usize
private abbrev Candidate := Node × Block 32#usize × U64

private def candidate (t : Candidate) : Bytes × Nat × List Nat :=
  (native t.1.val, t.2.2.val, base2b (native t.2.1.val) Sphincs.forsTreeHeight Sphincs.forsTreeCount)

private theorem kept (idx : Nat) (hi : idx < 2^30) :
    (Spec.position idx 2).2 < 2^10 ↔ idx < 2^20 := by
  change idx / 1024 % 1048576 < 1024 ↔ idx < 1048576
  omega

private def search (sk : Spec.SecretKey) (msg : Key) (n : Nat) (r : Node) :=
  run (Spec.randomizer sk (native msg.val) n (Spec.toNat (native r.val)))

private theorem search_body (key message : Key) (sk : Spec.SecretKey)
    (hk : native key.val = sk.P ++ sk.root) (hh : sk.b = 10)
    (rho : Node) (limit attempt : U64) (ha : attempt.val ≤ limit.val) :
    signing.find_randomizer_loop.body key message limit rho attempt ⦃ out =>
      match out with
      | .done r => r.map candidate = search sk message (limit.val-attempt.val) rho
      | .cont (r,a) => a.val = attempt.val+1 ∧ a.val ≤ limit.val ∧
          search sk message (limit.val-a.val) r = search sk message (limit.val-attempt.val) rho ⦄ := by
  unfold signing.find_randomizer_loop.body
  split <;> rename_i hrun
  · have hlt : attempt.val < limit.val := hrun
    have hsucc : limit.val-attempt.val = (limit.val-(attempt.val+1))+1 := by omega
    step with digest_bytes as ⟨d,hd⟩
    step with digest_index as ⟨idx,hi⟩
    have hi' : idx.val = Spec.toNat (((native d.val).drop 22).take 4) % 2^25 * 2^5 +
        ((native d.val).getD 26 0).toNat % 2^5 := hi
    have hb : idx.val < 2^30 := by omega
    have hrho : Spec.be Spec.N (Spec.toNat (native rho.val)) = native rho.val := by
      simpa [Spec.N, native] using bigEndian_toNat (native rho.val)
    rw [hk, ← List.append_assoc] at hd
    have hlen : (native d.val).length = 32 := by simp [native]
    have hdig : run (Spec.digest (native rho.val) sk.P sk.root (native message.val)) =
        (idx.val, base2b (native d.val) Sphincs.forsTreeHeight Sphincs.forsTreeCount) := by
      simp only [Spec.digest, run_bind, run_pure, ← hd, ← hi', fors_indices _ hlen]
    step as ⟨h0,he0⟩
    step as ⟨h1,he1⟩
    have h0' : h0 = 5#u32 := by simpa [params.LAYER_HEIGHTS,Aeneas.Std.Array.make] using he0
    have h1' : h1 = 5#u32 := by simpa [params.LAYER_HEIGHTS,Aeneas.Std.Array.make] using he1
    rw [h0',h1']
    step as ⟨total,ht⟩
    simp only [lift,bind_ok]
    have hc : (UScalar.cast .U32 params.KEPT_HEIGHT).val = 10 := by
      simp [params.KEPT_HEIGHT,UScalar.cast_val_eq]
    have hten : total = 10#u32 := by apply UScalar.eq_of_val_eq; scalar_tac
    have hkept : UScalar.cast .U32 params.KEPT_HEIGHT = 10#u32 := UScalar.eq_of_val_eq hc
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
    unfold search
    rw [hsucc,Spec.randomizer,run_bind,hrho,hdig]
    simp only [hh,kept _ hb]
    split <;> rename_i hbranch
    · simp only [hiff.mp hbranch, ite_true, WP.spec_ok, Option.map_some, candidate, run_pure]
    · simp only [hiff.not.mp hbranch, ite_false]
      step with next_randomizer_spec as ⟨r,hr⟩
      step as ⟨a,ha'⟩
      exact ⟨ha',by omega,by rw [ha',hr,decode_be]; rfl⟩
  · have hstop : limit.val-attempt.val = 0 := by have hn : ¬attempt.val < limit.val := hrun; omega
    simp [hstop, search, Spec.randomizer, run_pure]

/-- Both the first accepted candidate and exhaustion agree, for any search limit. -/
theorem find_randomizer (key message : Key) (rho : Node) (limit : U64)
    (sk : Spec.SecretKey) (hk : native key.val = sk.P ++ sk.root) (hh : sk.b = 10) :
    signing.find_randomizer key message rho limit ⦃ out =>
      out.map (fun t => (native t.1.val, t.2.2.val,
        base2b (native t.2.1.val) Sphincs.forsTreeHeight Sphincs.forsTreeCount)) =
        run (Spec.randomizer sk (native message.val) limit.val (Spec.toNat (native rho.val))) ⦄ := by
  unfold signing.find_randomizer signing.find_randomizer_loop
  apply loop.spec_decr_nat (fun s : Node × U64 => limit.val-s.2.val)
    (fun s => s.2.val ≤ limit.val ∧ search sk message (limit.val-s.2.val) s.1 = search sk message limit.val rho)
  · rintro ⟨r,a⟩ ⟨hle,hinv⟩
    apply WP.spec_mono (search_body key message sk hk hh r limit a hle)
    intro out hout
    cases out with
    | done v => exact hout.trans hinv
    | cont s =>
      rcases s with ⟨r',a'⟩
      rcases hout with ⟨ha,hl,hr⟩
      exact ⟨⟨hl,hr.trans hinv⟩,by dsimp only; omega⟩
  · simp

private theorem new_context (key : Key) : hash.HashContext.new key ⦃ _ => True ⦄ := by
  unfold hash.HashContext.new
  simp only [params.NODE_BYTES, alloy_primitives.bits.fixed.FixedBytes.Insts.CoreOpsIndexIndex.index,
    lean_sphincs.core.ops.index.IndexArray, Aeneas.Std.core.ops.index.IndexArray]
  step*

/-- For a cached key with the reference public bytes, randomizer exhaustion
    returns the exact signing error before the top tree is accessed. -/
theorem randomizer_exhausted (key : signing.SigningKey) (msg : Key)
    (sk : Spec.SecretKey)
    (hseed : (run (Spec.keygen (native key.seed.val) Spec.Profile.standard.b)).2 = sk)
    (hkey : native key.public_key.val = sk.P ++ sk.root)
    (h : run (Spec.randomizer sk (native msg.val) Spec.ATTEMPTS
      (Spec.toNat ((run (Spec.keccak256 (sk.prf ++ sk.P ++ Spec.FRAME ++ native msg.val))).take Spec.N))) =
        none) :
    signing.SigningKey.sign key msg ⦃ out => out = .Err .RandomizerExhausted ⦄ := by
  have hh : sk.b = 10 := by
    rw [← hseed, Spec.keygen]
    simp only [ite_eq_left (by decide : Spec.Profile.standard.b < 20), run_bind, run_pure]
    rfl
  have limit : signing.COUNTER_LIMIT = ok 4294967296#u64 := by
    unfold signing.COUNTER_LIMIT
    rfl
  unfold signing.SigningKey.sign
  step with expand_key as ⟨p,prf,hp,hprf⟩
  rw [hseed] at hp hprf
  step with randomizer_bytes as ⟨rho,hr⟩
  rw [hp,hprf] at hr
  simp only [limit, bind_ok, signing.sign_prepared]
  step with new_context
  step with find_randomizer key.public_key msg rho 4294967296#u64 sk hkey hh as ⟨o,ho⟩
  rw [hr, show 4294967296 = Spec.ATTEMPTS from rfl, h] at ho
  rw [Option.map_eq_none_iff.mp ho]
  simp only [core.option.Option.ok_or, bind_ok, core.result.Result.Insts.CoreOpsTry.branch,
    core.result.Result.Insts.CoreOpsTry_traitFromResidualResult.from_residual,
    core.convert.FromSame.from]
  step*

end V160.Source

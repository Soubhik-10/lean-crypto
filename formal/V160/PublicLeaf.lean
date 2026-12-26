module
public import LeanSphincs.Walk
public import LeanSphincs.Layer
public import V160.Layers
import all LeanSphincs.Hash
import all LeanSphincs.Contracts
import all V160.Roots

@[expose] public section
namespace V160.Source
open Aeneas Aeneas.Std Result lean_sphincs.v160 leanSphincs HashSig
attribute [local irreducible] run keccak Spec.th Spec.keygen Spec.secrets Spec.chain Spec.wotsPk
  Spec.merkle Keccak.padBlock Keccak.rateBytes LeanVM.Semantics.keccakF1600 Keccak.absorbBlockWith
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192
local notation "State" => alloy_primitives.utils.Keccak256

private theorem run_stream (input : Bytes) (h : input.length = 74) (n : Nat) :
    run (Spec.shake256 input n) =
      (Keccak.shake256With (m := Id) LeanVM.Semantics.keccakF1600 input n).run.toList := by
  have hb (s : Model.KeccakState) (xs : Bytes) :
      run (Keccak.absorbBlockWith Model.queryPermutation s xs) =
        (Keccak.absorbBlockWith (m := Id) LeanVM.Semantics.keccakF1600 s xs).run := by
    with_unfolding_all rfl
  have hp (s : Model.KeccakState) : run (Model.queryPermutation s) =
      LeanVM.Semantics.keccakF1600 s := by with_unfolding_all rfl
  have squeeze (m : Nat) (s : Model.KeccakState) :
      run (Keccak.squeezeWith Model.queryPermutation m s) =
        (Keccak.squeezeWith (m := Id) LeanVM.Semantics.keccakF1600 m s).run := by
    induction m generalizing s with
    | zero => rw [Keccak.squeezeWith, run_pure]; rfl
    | succ m ih =>
      simp only [Keccak.squeezeWith, run_bind, run_pure, hp, ih]
      rfl
  rw [Spec.shake256, run_map, Keccak.shake256With, Keccak.shake256With, h]
  simp only [show 74 / Keccak.rate = 0 from rfl, Keccak.absorbWith, run_bind, run_pure, hb, squeeze]
  rfl

private theorem stream_prefix (π : Model.KeccakState → Id Model.KeccakState)
    (input : Bytes) (m n : Nat) (h : m ≤ n) :
    (Keccak.shake256With π input m).run.toList =
      (Keccak.shake256With π input n).run.toList.take m := by
  let output (k : Nat) (s : Model.KeccakState) :=
    (Keccak.squeezeWith π k s).run.flatMap Vector.toList
  have more (i j : Nat) (le : i ≤ j) (s : Model.KeccakState) :
      ∃ tail, output i s ++ tail = output j s ∧ (output i s).length = 136 * (i+1) := by
    induction i generalizing j s with
    | zero =>
      cases j with
      | zero => exact ⟨[], List.append_nil _, by simp [output, Keccak.squeezeWith]⟩
      | succ j =>
        refine ⟨output j (π s), ?_, ?_⟩ <;>
          simp [output, Keccak.squeezeWith, Id.run, Bind.bind, Pure.pure]
    | succ i ih =>
      cases j with
      | zero => omega
      | succ j =>
        obtain ⟨tail, ht, hl⟩ := ih j (by omega) (π s)
        have step (k : Nat) : output (k+1) s =
            (Keccak.rateBytes s).toList ++ output k (π s) := by rfl
        refine ⟨tail, ?_, ?_⟩
        · rw [step, step j, List.append_assoc, ht]
        · rw [step, List.length_append, Vector.length_toList, hl]; omega
  apply List.ext_getElem
  · simp [Nat.min_eq_left h]
  · intro i hi hj
    rw [List.getElem_take]
    simp only [Vector.length_toList] at hi
    let state := Keccak.absorbWith π Keccak.shakePadFirst (input.length / Keccak.rate)
      (Vector.replicate 25 0) input
    obtain ⟨tail, ht, hl⟩ := more ((m-1)/Keccak.rate) ((n-1)/Keccak.rate)
      (by change (m-1)/136 ≤ (n-1)/136; omega) state
    have hi' : i < (output ((m-1)/Keccak.rate) state).length := by
      rw [hl]; change i < 136 * ((m-1)/136+1); omega
    simp only [Keccak.shake256With, Id.run, Bind.bind, Pure.pure, Vector.getElem_toList, Vector.getElem_ofFn]
    change (output ((m-1)/Keccak.rate) state).getD i 0 = (output ((n-1)/Keccak.rate) state).getD i 0
    rw [← ht, read_at _ _ _ hi', read_at _ _ _ (by simp; omega), List.getElem_append_left hi']

/-- A translated 20-byte read agrees with the indexed field of the single
    reference SHAKE request, including reads crossing a rate boundary. -/
theorem take_secret (p s a : Bytes) (count i : Nat) (hlen : (p ++ a ++ s).length = 74)
    (hi : i < count) :
    hash.SecretReader.take 20#usize ⟨p ++ a ++ s, 20*i⟩ ⦃ out =>
      native out.1.val = (run (Spec.secrets p s count a)).getD i [] ∧
      out.2 = ⟨p ++ a ++ s, 20*(i+1)⟩ ⦄ := by
  apply WP.spec_mono (secret_reader_take_spec _ _)
  rintro ⟨bytes, next⟩ ⟨hb, hr⟩
  dsimp only at hb hr ⊢
  constructor
  · rw [hb, Spec.secrets, run_map, chunks_eq _ Spec.N count (by rw [shake_length, Nat.mul_comm]) (by decide)]
    rw [read_at _ _ _ (by simp [chunks,hi])]
    simp only [chunks, List.getElem_map, List.getElem_range, Spec.N, native, Implementation.Shake256.read,
      List.map_map, Function.comp_def, show (20#usize).val = 20 from rfl, List.map_id_fun', id_eq]
    rw [run_stream _ hlen, List.take_drop]
    exact congrArg (List.drop (20*i)) (stream_prefix LeanVM.Semantics.keccakF1600 _ (20*i+20) (count*20) (by omega))
  · rw [hr]
    simp [Implementation.Shake256.read, Nat.mul_succ]

private def chainsAt (p s : Bytes) (l t k : Nat) (stop : Nat → Nat) (n : Nat) :=
  (((run (Spec.wotsSecrets p s l t k)).zipIdx.take n).map fun (x,i) =>
    run (Spec.chain p l t k i x 0 (stop i))).flatten

private theorem chains_next (p s : Bytes) (l t k : Nat) (stop : Nat → Nat) (i : Nat) (hi : i < 40) :
    chainsAt p s l t k stop (i+1) = chainsAt p s l t k stop i ++
      run (Spec.chain p l t k i ((run (Spec.wotsSecrets p s l t k)).getD i []) 0 (stop i)) := by
  have len : (run (Spec.wotsSecrets p s l t k)).length = 40 :=
    (secrets_shape _ _ Spec.V (Spec.adrs l t Spec.WOTS_PRF k)).1
  have h : i < (run (Spec.wotsSecrets p s l t k)).zipIdx.length := by simpa [len] using hi
  unfold chainsAt
  rw [List.take_succ_eq_append_getElem h, List.map_append, List.flatten_append, List.getElem_zipIdx,
    Nat.zero_add, read_at _ _ _ (by omega)]
  simp only [List.map_cons, List.map_nil, List.flatten_cons, List.flatten_nil, List.append_nil]

private theorem leaf_loop (a : hash.HashContext) (acc : State) (p s : Bytes) (l t k : Nat)
    (hlen : (p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s).length = 74)
    (ha : native (a.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++
      Spec.be 1 Spec.CHAIN ++ Spec.be 4 k) :
    wots.public_leaf_loop a acc ⟨p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s, 0⟩ 0#usize ⦃ out =>
      out.1.val.take 34 = a.val.take 34 ∧
      native out.2 = native acc ++ chainsAt p s l t k (fun _ => Spec.W-1) 40 ⦄ := by
  unfold wots.public_leaf_loop
  apply loop.spec_decr_nat
    (fun st : hash.HashContext × State × hash.SecretReader × Usize => 40-st.2.2.2.val)
    (fun (addr,b,r,i) => i.val ≤ 40 ∧ addr.val.take 34 = a.val.take 34 ∧
      r = ⟨p ++ Spec.adrs l t Spec.WOTS_PRF k ++ s, 20*i.val⟩ ∧
      native b = native acc ++ chainsAt p s l t k (fun _ => Spec.W-1) i.val)
  · rintro ⟨addr,b,r,i⟩ ⟨hi,had,hr,hb⟩
    dsimp only at hi had hr hb ⊢
    subst r
    unfold wots.public_leaf_loop.body
    simp only [params.WOTS_CHAINS]
    by_cases go : i.val < 40
    · simp only [ite_eq_left (show i < 40#usize by scalar_tac)]
      step with take_secret p s _ 40 i.val hlen go as ⟨v,r',hv,hr'⟩
      simp only [alloy_primitives.bits.fixed.FixedBytes.new, lift, bind_ok]
      have hc : (UScalar.cast .U32 i).val = i.val := by scalar_tac
      step with walk_chain addr (UScalar.cast .U32 i) 0#u8 params.CHAIN_END v p l t k
        (by rw [had,ha]) as ⟨n,addr',hn,had'⟩
      simp only [alloy_primitives.utils.Keccak256.update,
        alloy_primitives.bits.fixed.FixedBytes.Insts.CoreConvertAsRefSliceU8.as_ref]
      step as ⟨j,hj⟩
      refine ⟨by omega,had'.trans had,by rw [hj,hr'],?_,by omega⟩
      have app (x y : List U8) : native (x ++ y) = native x ++ native y := List.map_append
      rw [app, show n.to_slice.val = n.val by simp [Aeneas.Std.Array.to_slice], hn,hc,hv,hj,
        hb, chains_next _ _ _ _ _ _ _ go, List.append_assoc]
      with_unfolding_all rfl
    · simp only [ite_eq_right (show ¬i < 40#usize by scalar_tac), WP.spec_ok]
      rw [show i.val = 40 by omega] at hb
      exact ⟨had,hb⟩
  · exact ⟨by decide,rfl,rfl,by simp [chainsAt]⟩

/-- The two scalar WOTS+C loops use the same secret stream and chain address. -/
theorem chain_secrets (a : hash.HashContext) (seed : Block 32#usize) (j : U32)
    (p : Bytes) (l t : Nat) (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    wots.chain_secrets a seed j ⦃ out =>
      out.1 = ⟨p ++ Spec.adrs l t Spec.WOTS_PRF j.val ++ native seed.val, 0⟩ ∧
      out.2.val.take 29 = a.val.take 29 ∧
      native (out.2.val.take 34) = p ++ Spec.be 1 l ++ Spec.be 8 t ++
        Spec.be 1 Spec.CHAIN ++ Spec.be 4 j.val ⦄ := by
  unfold wots.chain_secrets
  step with domain_address a _ j p l t ha as ⟨prf,hprf,h34,_⟩
  rw [show wots.WOTS_PRF.val = Spec.WOTS_PRF by with_unfolding_all rfl] at h34
  step with set_position as ⟨ctx,hctx,hinput⟩
  rw [h34] at hinput
  have pre := congrArg (List.take 29) hctx
  simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 34),hprf] at pre
  step with hash_context_secrets_spec as ⟨r,hr⟩
  have stream : r = (⟨p ++ Spec.adrs l t Spec.WOTS_PRF j.val ++ native seed.val, 0⟩ : hash.SecretReader) := by
    rw [hr,List.map_append]
    change Implementation.Shake256.finalize (native (ctx.val.take 42) ++ native seed.val) = _
    rw [hinput]
    simp only [Spec.adrs, List.append_assoc, Implementation.Shake256.finalize]
  step with domain_address ctx _ j p l t (by rw [pre,ha]) as ⟨ch,hch,hchain,_⟩
  rw [show wots.WOTS_CHAIN.val = Spec.CHAIN by with_unfolding_all rfl] at hchain
  exact ⟨stream,hch.trans pre,hchain⟩

/-- The translated WOTS+C leaf derives forty secrets, walks each chain
    to its endpoint, and compresses the endpoints in chain order. -/
theorem public_leaf (a : hash.HashContext) (seed : Block 32#usize) (j : U32)
    (p : Bytes) (l t : Nat) (hp : p.length = 20)
    (ha : native (a.val.take 29) = p ++ Spec.be 1 l ++ Spec.be 8 t) :
    wots.public_leaf a seed j ⦃ out =>
      out.2.val.take 29 = a.val.take 29 ∧ native out.1.val =
        run (Spec.wotsPk p (native seed.val) l t j.val) ⦄ := by
  unfold wots.public_leaf
  step with domain_address a _ j p l t ha as ⟨pk,hpk,_,hfull⟩
  rw [show wots.WOTS_PUBLIC_KEY.val = Spec.WOTS_PK by with_unfolding_all rfl] at hfull
  step with accumulator as ⟨acc,hacc⟩
  step with chain_secrets pk seed j p l t (by rw [hpk,ha]) as ⟨r,ch,stream,hch,hchain⟩
  simp only [stream]
  step with leaf_loop ch acc p (native seed.val) l t j.val
    (by simp [hp,Spec.adrs,Spec.be,native]) hchain as ⟨addr,b,haddr,hb⟩
  simp only [alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec as ⟨n,hn⟩
  have hpre := congrArg (List.take 29) haddr
  simp only [List.take_take, Nat.min_eq_left (by decide : 29 ≤ 34), hch,hpk] at hpre
  refine ⟨hpre,?_⟩
  have len : (run (Spec.wotsSecrets p (native seed.val) l t j.val)).length = 40 :=
    (secrets_shape _ _ Spec.V (Spec.adrs l t Spec.WOTS_PRF j.val)).1
  unfold chainsAt at hb
  rw [List.take_of_length_le (by simp [len])] at hb
  rw [hn,show ∀ ys : List U8, native (ys.take 20) = (native ys).take 20 from
    fun ys => by simp [native],keccak_input,hb,hacc,hfull,Spec.wotsPk,run_bind,run_bind,run_mapM,run_th]
  rfl

theorem kept_leaf (seed : Block 32#usize) (sk : Spec.SecretKey)
    (hk : (run (Spec.keygen (native seed.val) Spec.Profile.standard.b)).2 = sk)
    (addr : hash.HashContext) (j : U32) (hj : j.val < 1024)
    (ha : native (addr.val.take 29) = sk.P ++ Spec.be 1 2 ++ Spec.be 8 0) :
    wots.public_leaf addr seed j ⦃ out =>
      out.2.val.take 29 = addr.val.take 29 ∧ native out.1.val = (sk.kept.getD 0 []).getD j.val [] ⦄ := by
  have htop := keygen_top (native seed.val)
  rw [hk] at htop
  have hs : sk.S = native seed.val := by
    rw [← hk, Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure]
  have hp : sk.P.length = 20 := by
    rw [← hk, Spec.keygen]
    simp only [show Spec.Profile.standard.b = 10 from rfl, ite_eq_left (by decide : 10 < 20),
      run_bind, run_pure, List.length_take, shake_length]
    rfl
  rw [htop.2.1,hs,xmss,get_row _ _ 10 0 (by decide),row,
    read_at _ _ _ (by simp; exact hj), List.getElem_map, List.getElem_range]
  exact public_leaf addr seed j sk.P 2 0 hp ha

end V160.Source

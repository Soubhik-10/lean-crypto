module
public import V160.Layers
public import V160.Openings

@[expose] public section

namespace V160
open leanSphincs HashSig
attribute [local irreducible] run keccak th Spec.merkle Spec.wotsPk Spec.chain Spec.randomizer
  Spec.forsSign Spec.position Spec.secrets Spec.wotsCounter Spec.wotsSign Spec.wotsPkFromSig
  Spec.signLayer Spec.verifyLayer Spec.ATTEMPTS Spec.climb
set_option maxHeartbeats 750000

private theorem found (sk : Spec.SecretKey) (m : Bytes) (attempts start : Nat)
    (r : Bytes) (i : Nat) (is : List Nat)
    (h : run (Spec.randomizer sk m attempts start) = some (r,i,is)) :
    r.length = 20 ∧ run (Spec.digest r sk.P sk.root m) = (i,is) ∧
      (Spec.position i 2).2 < 2^sk.b := by
  induction attempts generalizing start with
  | zero => rw [Spec.randomizer, run_pure] at h; contradiction
  | succ n ih =>
    simp only [Spec.randomizer, run_bind] at h
    split at h
    · rw [run_pure] at h
      cases h
      exact ⟨by simp [Spec.be, Spec.N], rfl, by assumption⟩
    · exact ih _ h

private theorem bounds (r p root m : Bytes) (i : Nat) (is : List Nat)
    (h : run (Spec.digest r p root m) = (i,is)) :
    i < 2^30 ∧ is.length = Spec.K ∧ ∀ j ∈ is, j < 2^Spec.A := by
  rw [Spec.digest, run_bind, run_pure] at h
  cases h
  refine ⟨by omega, by simp, ?_⟩
  intro j hj
  obtain ⟨k,_,rfl⟩ := List.mem_map.mp hj
  exact Nat.mod_lt _ (by decide)

private theorem verify_parts (sk : Spec.SecretKey) (m r f a b c u v w : Bytes)
    (i : Nat) (is : List Nat) (hp : sk.P.length = 20) (ht : sk.root.length = 20)
    (hm : m.length = 40) (hr : r.length = 20) (hf : f.length = 3740)
    (ha : a.length = 904) (hb : b.length = 904) (hc : c.length = 1204)
    (d : run (Spec.digest r sk.P sk.root m) = (i,is))
    (fr : run (Spec.forsPkFromSig sk.P (Spec.position i 0).1 (Spec.position i 0).2 is f) = u)
    (h0 : run (Spec.verifyLayer sk.P i 0 u a) = some v)
    (h1 : run (Spec.verifyLayer sk.P i 1 v b) = some w)
    (h2 : run (Spec.verifyLayer sk.P i 2 w c) = some sk.root) :
    verifyBytes (sk.P ++ sk.root) m (r ++ f ++ a ++ b ++ c) = true := by
  have good : ¬ ((sk.P ++ sk.root).length ≠ 2 * Spec.N ∨ m.length ≠ Spec.MSG_LEN ∨
      (r ++ f ++ a ++ b ++ c).length ≠ Spec.SIG) := by
    simp only [List.length_append, hp, ht, hm, hr, hf, ha, hb, hc]
    decide
  rw [← verify_slices, Spec.verify, ite_eq_right good]
  simp only [List.append_assoc, run_bind, run_pure, show Spec.N = 20 from rfl,
    show Spec.K * (Spec.A + 1) * 20 = 3740 from rfl, show 4 + Spec.V * 20 + 5 * 20 = 904 from rfl,
    ← List.drop_drop, take_field hp, drop_field hp, take_field hr, drop_field hr,
    take_field hf, drop_field hf, take_field ha, drop_field ha, take_field hb, drop_field hb,
    d, fr, h0, h1, h2, beq_self_eq_true]

/-- Every successful standard-profile reference signature verifies in the pinned leanVM model.
The two bounded searches may fail. No success or hash properties are assumed. -/
theorem sign_verify (seed : Vector UInt8 32) (m : Message) (sig : Bytes)
    (hs : run (Spec.sign (run (Spec.keygen seed.toList Spec.Profile.standard.b)).2
      m.bytes.toList) = some sig) :
    verifyBytes (run (Spec.keygen seed.toList Spec.Profile.standard.b)).1 m.bytes.toList sig = true := by
  have fields := keygen_fields seed
  have top := keygen_top seed.toList
  generalize run (Spec.keygen seed.toList Spec.Profile.standard.b) = keys at fields top hs ⊢
  rcases keys with ⟨pk,sk⟩
  obtain ⟨rfl,_,hp,ht,_⟩ := fields
  rw [Spec.sign, ite_eq_right (by simp [Spec.MSG_LEN]), run_bind, run_hash, run_bind] at hs
  dsimp only at hs
  cases hr : run (Spec.randomizer sk m.bytes.toList Spec.ATTEMPTS
      (Spec.toNat ((keccak (sk.prf ++ sk.P ++ Spec.FRAME ++ m.bytes.toList)).take Spec.N))) with
  | none => simp only [hr, run_pure] at hs; contradiction
  | some hit =>
    rcases hit with ⟨r,i,is⟩
    obtain ⟨lr,d,k⟩ := found _ _ _ _ _ _ _ hr
    obtain ⟨hi,hn,hb⟩ := bounds _ _ _ _ _ _ d
    have hf := fors_roundtrip sk.P sk.S (Spec.position i 0).1 (Spec.position i 0).2 is hn hb
    simp only [hr, run_bind] at hs
    generalize run (Spec.forsSign sk.P sk.S (Spec.position i 0).1 (Spec.position i 0).2 is) = pair at hf hs
    rcases pair with ⟨u,f⟩
    rcases ha : run (Spec.signLayer sk i 0 u) with _ | ⟨a,v⟩
    · simp only [ha, run_pure] at hs; contradiction
    simp only [ha, run_bind] at hs
    rcases hb' : run (Spec.signLayer sk i 1 v) with _ | ⟨b,w⟩
    · simp only [hb', run_pure] at hs; contradiction
    simp only [hb', run_bind] at hs
    rcases hc : run (Spec.signLayer sk i 2 w) with _ | ⟨c,root⟩
    · simp only [hc, run_pure] at hs; contradiction
    simp only [hc, run_pure, Option.some.injEq] at hs
    subst sig
    obtain ⟨la,va,_⟩ := signed_layer _ _ _ _ _ _ top hi k (by decide) ha
    obtain ⟨lb,vb,_⟩ := signed_layer _ _ _ _ _ _ top hi k (by decide) hb'
    obtain ⟨lc,vc,eq⟩ := signed_layer _ _ _ _ _ _ top hi k (by decide) hc
    rw [eq rfl] at vc
    exact verify_parts sk _ _ _ _ _ _ _ _ _ _ _ hp ht (by simp) lr hf.1 la lb lc d hf.2 va vb vc

end V160

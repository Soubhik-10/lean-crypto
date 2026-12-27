module
public import V160.ProductionLanes
public import V160.Reader
public import V160.X86Search
public import LeanSphincs.Parallel
public import RustCrypto.Hash.Statement
import all LeanSphincs.Contracts

@[expose] public section
namespace V160.Production
open leanSphincs HashSig
open OracleComp OracleSpec
open Batching.KeccakModel
open EthLib.Cryptography.Hash

attribute [local irreducible] run keccak Spec.keygen Spec.digest Spec.randomizer Spec.forsSign
  Spec.signLayer Spec.digits Spec.position Spec.ATTEMPTS
set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

/-- A projection may use any legal lane, with arbitrary unrelated work in
    the other lanes. A single slot denotes the external scalar primitive. -/
structure Plan (k : Kernel) where
  slot : Model.KeccakState → Slot k
  other : Model.KeccakState → Nat → Keccak.State

variable {k : Kernel}

def fromWords (x : Model.KeccakState) : Keccak.State :=
  ⟨x[0],x[1],x[2],x[3],x[4],x[5],x[6],x[7],x[8],x[9],x[10],x[11],x[12],
   x[13],x[14],x[15],x[16],x[17],x[18],x[19],x[20],x[21],x[22],x[23],x[24]⟩

theorem words (x : Model.KeccakState) : toStatement (fromWords x) = x := by
  apply Vector.ext
  intro i hi
  interval_cases i <;> rfl

def projectAnswer (p : Plan k) : QueryImpl Model.RandomPermutationOracles Id
  | .inl _ => ⟨0, Nat.zero_lt_succ _⟩
  | .inr (.forward s) => toStatement (step (p.slot s) (p.other s) (fromWords s))
  | .inr (.inverse s) => s

theorem same_answer (p : Plan k) : projectAnswer p = answer := by
  funext q
  cases q with
  | inl => rfl
  | inr op =>
    cases op with
    | inverse => rfl
    | forward s =>
      change toStatement (step (p.slot s) (p.other s) (fromWords s)) =
        LeanVM.Semantics.keccakF1600 s
      rw [step_eq, toStatement_permute, words]

def execute (p : Plan k) {α : Type} (x : Spec.Perm α) : α :=
  evalWithAnswerFn (projectAnswer p) x

theorem execute_eq (p : Plan k) {α : Type} (x : Spec.Perm α) : execute p x = run x := by
  rw [execute, same_answer, run]

/-- Message search consumes all 32 bytes, even when node hashing dispatches
    four at a time on a two-lane portable target. -/
theorem message_hash (rho : Fin k.messages → Bytes) (pk msg : Bytes) (i : Fin k.messages)
    (hr : ∀ j, (rho j).length = 20) (hp : pk.length = 40) (hm : msg.length = 40) :
    (digests rho (pk ++ Spec.FRAME ++ msg) i).toList =
      run (Spec.keccak256 (rho i ++ pk ++ Spec.FRAME ++ msg)) := by
  have tail : (pk ++ Spec.FRAME ++ msg).length = 100 := by
    rw [List.length_append, List.length_append, hp, hm]
    decide +kernel
  rw [message_lane rho _ i hr tail, run_hash, keccak]
  simp only [List.append_assoc]
  exact keccak256_bytes _

theorem counter_hash (w : Kernel) (a m : Bytes) (first limit : Nat) (i : Fin w.nodes)
    (ha : a.length = 42) (hm : m.length = 20) (hl : limit ≤ 2^32)
    (full : w.nodes ≤ limit-first) :
    nodes w (fun j => a ++ m ++ Spec.be 4 (first.toUInt32 + j.val.toUInt32).toNat) i =
      (keccak (a ++ m ++ Spec.be 4 (first+i.val))).take 20 := by
  rw [node_lane]
  · rw [(X86.counter_lane _ _ _ _ hl full i.isLt).2.1, bytes, keccak256_bytes, keccak]
  · simp [ha, hm, Spec.be]

open Aeneas Aeneas.Std Result lean_sphincs.v160
open Source (Block native signedBytes messageOf)

def keygen (p : Plan k) (seed : Block 32#usize) :=
  execute p (Spec.keygen (native seed.val) Spec.Profile.standard.b)

theorem reader_prefix (base : _root_.Vector UInt8 29) (domain : UInt8) (key pos : UInt32)
    (pk : Bytes) (layer tree : Nat)
    (h : base.toList = pk ++ Spec.be 1 layer ++ Spec.be 8 tree) :
    SharedShake.Consumers.address base domain key pos =
      pk ++ Spec.adrs layer tree domain.toNat key.toNat 0 pos.toNat := by
  rw [Reader.address_bytes, h, Spec.adrs]
  simp only [LeanCrypto.BigEndian.encode, Spec.be, List.append_assoc]

/-- Substitute the two actual shared-reader outputs for the public seed
    and PRF key. Keep the already constructed root and cached paths. -/
def sharedKey (p : Plan k) (seed : Block 32#usize) : Spec.SecretKey :=
  let o := (Reader.expand ⟨(native seed.val).toArray, by simp [native]⟩).1
  {(keygen p seed).2 with P := o.take Spec.N, prf := o.drop Spec.N}

theorem shared_key (p : Plan k) (seed : Block 32#usize) :
    sharedKey p seed = (keygen p seed).2 := by
  have domain : SharedShake.keyPrefix = Spec.TAG ++ List.replicate 8 0 ++
      Spec.be 1 Spec.Profile.standard.b ++ Spec.adrs 0 0 Spec.KEYS := by decide +kernel
  have len : (SharedShake.keyPrefix ++ native seed.val).length = 74 := by
    simp [SharedShake.v160_prefix.2.1, native]
  let input : _root_.Vector UInt8 32 := ⟨(native seed.val).toArray, by simp [native]⟩
  have raw : input.toList = native seed.val := by simp [input, _root_.Vector.toList]
  have expansion : (Reader.expand input).1 =
      run (Spec.shake256 (SharedShake.keyPrefix ++ native seed.val) 52) := by
    rw [Reader.expanded, raw, Source.run_shake _ len]
  rw [sharedKey, expansion, domain, keygen, execute_eq]
  simp only [Spec.keygen, ite_eq_left (by decide : Spec.Profile.standard.b < 20),
    run_bind, run_pure, show Spec.N + 32 = 52 by rfl]

theorem generated (p : Plan k) (seed : Block 32#usize) :
    signing.SigningKey.from_seed seed ⦃ key =>
      key.seed = seed ∧ native key.public_key.val = (keygen p seed).1 ∧
        Source.CacheMatches key.top (keygen p seed).2 ⦄ := by
  rw [keygen, execute_eq]
  exact Source.prepared_keygen seed

theorem verifier (p : Plan k) (key msg : Block 40#usize) (sig : Slice U8) :
    lean_sphincs.v160.verify key msg sig =
      ok (execute p (Spec.verify (native key.val) (native msg.val) (native sig.val))) := by
  rw [execute_eq, Source.verify_reference]

/-- The SIMD input is the successive 160-bit randomizer sequence. Each
    candidate is paired with the digest in that same lane. -/
def randomizers (k : Kernel) (start : Nat) (i : Fin k.messages) :=
  Spec.be Spec.N (X86.bump^[i.val] start)

def candidates (k : Kernel) (sk : Spec.SecretKey) (m : Bytes) (start : Nat) :=
  let r := randomizers k start
  let hashes := digests r (sk.P ++ sk.root ++ Spec.FRAME ++ m)
  List.ofFn fun i =>
    let d := (hashes i).toList
    let idx := Spec.toNat ((d.drop 22).take 4) % 2^25 * 2^5 + (d.getD 26 0).toNat % 2^5
    let bits := Spec.toNat (d.take 22)
    let indices := (List.range Spec.K).map fun j => bits / 2^(176-Spec.A*(j+1)) % 2^Spec.A
    if idx >>> X86.shift = 0 then some (r i,idx,indices) else none

theorem candidate_order (k : Kernel) (sk : Spec.SecretKey) (m : Bytes) (start : Nat)
    (hp : (sk.P ++ sk.root).length = 40) (hm : m.length = 40) :
    candidates k sk m start =
      X86.vector X86.bump (X86.candidate sk m) k.messages start := by
  have hr : ∀ j, (randomizers k start j).length = 20 := by
    intro j
    simp [randomizers, Spec.be, Spec.N]
  apply List.ext_getElem
  · simp [candidates, X86.vector]
  intro i hi _
  simp only [candidates, List.getElem_ofFn, message_hash _ _ _ _ hr hp hm]
  simp only [X86.vector, List.getElem_map, List.getElem_range, X86.candidate, Spec.digest,
    run_bind, run_pure, randomizers, List.append_assoc]

/-- Full groups test lanes left to right, then use the scalar tail. -/
def scan (k : Kernel) (sk : Spec.SecretKey) (m : Bytes) (tail : Nat) :
    Nat → Nat → Option (Bytes × Nat × List Nat)
  | 0, start => X86.scalar X86.bump (X86.candidate sk m) tail start
  | n+1, start =>
    match (candidates k sk m start).findSome? id with
    | some hit => some hit
    | none => scan k sk m tail n (X86.bump^[k.messages] start)

theorem first_candidate (k : Kernel) (sk : Spec.SecretKey) (m : Bytes) (limit start : Nat)
    (hp : (sk.P ++ sk.root).length = 40) (hm : m.length = 40) (hb : sk.b = 10) :
    scan k sk m (limit%k.messages) (limit/k.messages) start =
      run (Spec.randomizer sk m limit start) := by
  rw [← X86.find_randomizer k.messages sk hb, X86.search]
  generalize limit/k.messages = n
  induction n generalizing start with
  | zero => rfl
  | succ n ih =>
    rw [scan, X86.groups, candidate_order _ _ _ _ hp hm]
    cases (X86.vector X86.bump (X86.candidate sk m) k.messages start).findSome? id <;> simp only [ih]

theorem code_lane (p : Bytes) (l t leaf : Nat) (m : Bytes) (first limit : Nat)
    (i : Fin k.nodes) (hp : p.length = 20) (hm : m.length = 20)
    (hl : limit ≤ 2^32) (full : k.nodes ≤ limit-first) (out : Block 20#usize)
    (ho : native out.val = nodes k (fun j =>
      p ++ Spec.adrs l t Spec.ENCODING leaf ++ m ++
        Spec.be 4 (first.toUInt32 + j.val.toUInt32).toNat) i) :
    wots.codeword out ⦃ r =>
      r.map (fun d => (first+i.val, d.val.map UScalar.val)) =
        X86.code p l t leaf m (first+i.val) ⦄ := by
  have ha : (p ++ Spec.adrs l t Spec.ENCODING leaf).length = 42 := by
    simp [Spec.adrs, Spec.be, hp]
  rw [counter_hash k _ _ _ _ i ha hm hl full] at ho
  apply WP.spec_mono (Source.codeword out _ (keccak_length _) ho)
  intro r h
  simp only [X86.code, Spec.digits, run_bind, run_map, run_hash, run_pure, base2b, keccak_length,
    X86.target, Spec.V] at h ⊢
  change r.map _ = if _ then _ else _ at h
  rw [show r.map (fun d => (first+i.val, d.val.map UScalar.val)) =
      (r.map (fun d => d.val.map UScalar.val)).map (fun ds => (first+i.val, ds)) by
        cases r <;> rfl, h]
  exact (show ∀ ds : List Nat, (if ds.sum = 375 then some ds else none).map
      (fun z => (first+i.val,z)) = if ds.sum = 375 then some (first+i.val,ds) else none
    from fun ds => by split <;> rfl) _

/-- In both lower trees the two children receive fresh copies of the same
    prefix. The slice partition and the join order are those of fork_xmss. -/
def lowerTree (p : Plan k) (pk seed : Bytes) (l t : Nat) :=
  execute p (Spec.merkle (Spec.treeNode pk l t) 5
    ((List.range 32).map fun j => execute p (Spec.wotsPk pk seed l t j)))

theorem fork (p : Plan k) (a : hash.HashContext) (seed : Block 32#usize) (target : U32)
    (buf : Slice (Block 20#usize)) (pk : Bytes) (l t : Nat) (hp : pk.length = 20)
    (ht : target.val < 32) (hb : buf.val.length = 5)
    (ha : native (a.val.take 29) = pk ++ Spec.be 1 l ++ Spec.be 8 t) :
    let levels := lowerTree p pk (native seed.val) l t
    ∃ root addr serial siblings,
      Source.fork_xmss a seed 5#u32 target buf = ok (root,addr,siblings) ∧
      tree.build_xmss a seed 5#u32 target buf = ok (root,serial,siblings) ∧
      addr.val.take 29 = serial.val.take 29 ∧ addr.val.take 29 = a.val.take 29 ∧
      native root.val = (levels.getD 5 []).getD 0 [] ∧
      siblings.val.map (fun node => native node.val) = path levels target.val 5 := by
  obtain ⟨root,addr,serial,siblings,hfork,htree,heq⟩ :=
    Source.fork_eq_serial a seed target buf pk l t hp ht hb ha
  have h := Source.fork_xmss_path a seed 5#u32 target buf pk l t hp rfl ht (by rw [hb]; decide) ha
  rw [hfork, WP.spec_ok] at h
  have len : (path (xmss pk (native seed.val) l t 5) target.val 5).length = 5 := by simp [path]
  simp only [lowerTree, execute_eq]
  refine ⟨root,addr,serial,siblings,hfork,htree,heq,h.2.1,h.1,?_⟩
  exact h.2.2.trans (by rw [hb]; exact List.take_of_length_le len.le)

/-- One full message digest per portable lane, then node-width codeword
    searches. The two widths can differ in a single invocation. -/
def sign (p : Plan k) (sk : Spec.SecretKey) (m : Message) : Except signing.SignError Bytes := do
  let msg := m.bytes.toList
  let o := execute p (Spec.keccak256 (sk.prf ++ sk.P ++ Spec.FRAME ++ msg))
  let some (r,idx,indices) := scan k sk msg (Spec.ATTEMPTS%k.messages) (Spec.ATTEMPTS/k.messages)
      (Spec.toNat (o.take Spec.N)) | throw .RandomizerExhausted
  let (tree,leaf) := Spec.position idx 0
  let (node,fors) := execute p (Spec.forsSign sk.P sk.S tree leaf indices)
  X86.layers k.nodes sk idx 0 3 node (r ++ fors)

theorem detailed (p : Plan k) (sk : Spec.SecretKey) (m : Message)
    (hp : (sk.P ++ sk.root).length = 40) (hb : sk.b = 10) :
    sign p sk m = signDetailed sk m := by
  simp only [sign, signDetailed, execute_eq, run_hash, first_candidate k sk _ _ _ hp
    (show m.bytes.toList.length = 40 from _root_.Vector.length_toList) hb, signLayers, X86.layer_priority]
  cases run (Spec.randomizer sk _ _ _) <;> rfl

noncomputable def entry (pool : Bool) (key : signing.SigningKey) (msg : Block 40#usize) :=
  if pool then signing.SigningKey.sign_parallel key msg else signing.SigningKey.sign key msg

theorem cached (p : Plan k) (pool : Bool) (key : signing.SigningKey) (msg : Block 40#usize)
    (hk : native key.public_key.val = (keygen p key.seed).1)
    (ht : Source.CacheMatches key.top (keygen p key.seed).2) :
    entry pool key msg ⦃ out =>
      signedBytes out = sign p (keygen p key.seed).2 (messageOf msg) ⦄ := by
  have fields := keygen_fields ⟨(native key.seed.val).toArray, by simp [native]⟩
  simp only [_root_.Vector.toList] at fields
  rw [keygen, execute_eq] at hk ht ⊢
  obtain ⟨pk, size, _, _, _, hb, _⟩ := fields
  have result := Source.cached_sign key msg hk ht
  rw [detailed _ _ _ (pk ▸ size) hb]
  unfold entry
  rw [Source.sign_parallel_eq_cached key msg hk ht]
  simpa only [ite_self] using result

/-- One-shot and cached signing (including the pool path) use the same
    shared expansion even on a detailed search error. -/
theorem shared_sign (p : Plan k) (pool : Bool) (seed : Block 32#usize)
    (key : signing.SigningKey) (msg : Block 40#usize)
    (formed : signing.SigningKey.from_seed seed = ok key) :
    (signing.sign seed msg ⦃ out => signedBytes out = sign p (sharedKey p seed) (messageOf msg) ⦄) ∧
    (entry pool key msg ⦃ out => signedBytes out = sign p (sharedKey p seed) (messageOf msg) ⦄) := by
  have state := generated p seed
  rw [formed, WP.spec_ok] at state
  obtain ⟨hs,hk,ht⟩ := state
  subst seed
  rw [shared_key]
  refine ⟨?_, cached p pool key msg hk ht⟩
  have fields := keygen_fields ⟨(native key.seed.val).toArray, by simp [native]⟩
  simp only [_root_.Vector.toList] at fields
  obtain ⟨pk, size, _, _, _, hb, _⟩ := fields
  rw [keygen, execute_eq, detailed _ _ _ (pk ▸ size) hb]
  exact Source.sign_reference key.seed msg

/-- The key is shared by reference. Any list of pool/serial calls can
    use that same generated cache, including calls following an error. -/
theorem repeated (p : Plan k) (seed : Block 32#usize) (key : signing.SigningKey)
    (formed : signing.SigningKey.from_seed seed = ok key)
    (calls : List (Bool × Block 40#usize)) :
    Source.CacheMatches key.top (keygen p seed).2 ∧
    ∀ call ∈ calls, entry call.1 key call.2 ⦃ out =>
      signedBytes out = sign p (keygen p seed).2 (messageOf call.2) ⦄ := by
  have state := generated p seed
  rw [formed, WP.spec_ok] at state
  obtain ⟨hs,hk,ht⟩ := state
  subst seed
  exact ⟨ht,fun call _ => cached p call.1 key call.2 hk ht⟩

theorem success (p : Plan k) (pool : Bool) (seed : Block 32#usize)
    (key : signing.SigningKey) (msg : Block 40#usize) (sig : Block 6772#usize)
    (formed : signing.SigningKey.from_seed seed = ok key)
    (signed : entry pool key msg = ok (.Ok sig)) :
    sign p (keygen p seed).2 (messageOf msg) = .ok (native sig.val) ∧
    (native sig.val).length = 6772 ∧
    execute p (Spec.verify (native key.public_key.val) (native msg.val) (native sig.val)) = true := by
  have state := generated p seed
  rw [formed, WP.spec_ok] at state
  obtain ⟨hs,hk,ht⟩ := state
  subst seed
  have contract := cached p pool key msg hk ht
  rw [signed, WP.spec_ok] at contract
  refine ⟨contract.symm, by simp [native], ?_⟩
  rw [keygen, execute_eq] at hk ht
  rw [entry, Source.sign_parallel_eq_cached key msg hk ht, ite_self] at signed
  have scalar := Source.cached_sign key msg hk ht
  rw [signed, WP.spec_ok] at scalar
  have verified := Source.verify_signed key.public_key msg sig.to_slice
    ⟨(native key.seed.val).toArray, by simp [native]⟩ (messageOf msg) (by simp [messageOf])
    (by simpa only [_root_.Vector.toList, List.toList_toArray] using hk)
    (by rw [← sign_erasure]; simp [_root_.Vector.toList, ← scalar, signedBytes,
      Aeneas.Std.Array.to_slice, Except.toOption])
  rw [verifier p] at verified
  have accepted : ok true ⦃ x => x = true ⦄ := (WP.spec_ok _).mpr rfl
  rw [← verified, WP.spec_ok] at accepted
  simpa [Aeneas.Std.Array.to_slice] using accepted

end V160.Production

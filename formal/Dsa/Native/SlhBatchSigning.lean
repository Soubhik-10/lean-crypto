module
public import Dsa.Native.SlhBatch
public import Dsa.Native.SlhConstruction

@[expose] public section
namespace Dsa.Native.Slh.Batch
open LeanCrypto LeanCrypto.Shake Dsa.Slh

variable {p : SlhParams} {n width : Nat}

/-- Process complete WOTS+ groups followed by the scalar tail. The signing
    schedule records a slot at the requested digit, including 0 and 15. -/
def operations (n width : Nat) : Construction.Ops n where
  width := width
  wotsLeaf w := w.finish ((Schedule.positions width (2*n+3)).map fun i =>
    (Schedule.signing w i 0 15).1)
  wotsSig w msg :=
    let ds := digits msg.toList
    let jobs := ds.zip (Schedule.positions width ds.length)
    (jobs.map fun j => (Schedule.signing w j.2 j.1 15).2).filterMap id
  group := Schedule.group width

theorem ordered_ops (batch : Ordered p) (lanes : width = 2 ∨ width = 4) :
    Construction.Ordered (operations p.n width) := by
  obtain ⟨_,chains,groups,_⟩ := batch width lanes
  refine ⟨show 0 < width by omega, ?_, ?_, groups⟩
  · intro w
    simp only [operations, Schedule.positions_eq, Schedule.signing_eq, Wots.leaf]
  · intro w msg
    have slots := (chains w msg []).2.2
    simp only [operations, Schedule.positions_eq, ← List.zipIdx_eq_zip_range', slots]
    simp only [List.filterMap_map, Function.id_comp, List.filterMap_some]

variable (π : State → State)

def shake : Engine.Shake := fun input size =>
  ⟨(output .shake256 π input size).toArray, by simp [output_length]⟩

def stream (pieces : List Bytes) (size : Nat) : Field size :=
  let absorbed := pieces.foldl (update .shake256 π) initial
  let state := finish .shake256 π absorbed
  ⟨((List.range size).map (byteAt .shake256 π state)).toArray, by simp⟩

theorem stream_eq (pieces : List Bytes) (size : Nat) :
    stream π pieces size = shake π pieces.flatten size := by
  simp only [stream, updates, shake, output]

/-- The projected call has exactly the selected lane's seed, address and
    children. Other lanes can contain unrelated inputs. Scalar calls accept
    arbitrary byte lengths, including the unbatched suffix. -/
inductive Call (n width : Nat) : Bytes → Address → Bytes → Type where
  | scalar (seed addr data) : Call n width seed addr data
  | packed (seed : Field n) (addr : Fin width → Address) (left : Fin width → Field n)
      (right : Option (Fin width → Field n)) (j : Fin width) :
      Call n width seed.toList (addr j) ((left j).toList ++ rightBytes (right.map (· j)))

variable (m : Machine width)

def tweak {seed addr data} : Call n width seed addr data → Field n
  | .scalar s a d => stream π [s,a.bytes,d] n
  | .packed s a l r j => ⟨(shortHashes m s a l r j).toArray, by simp [shortHashes]⟩

abbrev Calls (n width : Nat) := ∀ seed addr data, Call n width seed addr data

def hashes (p : SlhParams) (calls : Calls p.n width) : Verify.Hashes p where
  stream := stream π
  tweak seed addr data := tweak π m (calls seed addr data)

theorem tweak_eq (batch : Ordered p) (lanes : width = 2 ∨ width = 4) (ok : Contract m π)
    {seed addr data} (call : Call p.n width seed addr data) :
    tweak π m call = shake π (seed ++ addr.bytes ++ data) p.n := by
  cases call with
  | scalar => simp [tweak, stream_eq, List.append_assoc]
  | packed =>
    have lane := (batch width lanes).1 m π ok
    simp only [tweak, lane, input, List.append_assoc, shake]

theorem hash_contract (batch : Ordered p) (lanes : width = 2 ∨ width = 4)
    (little : ∀ bytes k, m.store (m.load bytes) k = bytes k)
    (project : ∀ states j, m.permute states j = π (states j)) (calls : Calls p.n width) :
    Verify.HashContract (hashes π m p calls) (shake π) :=
  ⟨stream_eq π, fun s a d => tweak_eq π m batch lanes ⟨little,project⟩ (calls s a d)⟩

/-- For the same checked encoding and random field, preparation succeeds
    and both signers write the exact signature accepted by the verifier. -/
def Signing (p : SlhParams) : Prop :=
  ∃ v : Engine.Supported p, ∀ width, width = 2 ∨ width = 4 →
    ∀ (π : State → State) (m : Machine width),
    (∀ bytes k, m.store (m.load bytes) k = bytes k) →
    (∀ states j, m.permute states j = π (states j)) →
    ∀ (calls : Calls p.n width) bits, 32 ≤ bits →
    ∀ bytes sk (buf msg ctx dst : Bytes) random,
    Construction.checked v (shake π) (operations p.n width) bytes = some sk →
    buf.length = RustSlhApi.cacheLen p → ctx.length ≤ 255 → dst.length = RustSlh.signatureLen p →
    let h := hashes π m p calls
    let sig := Construction.signature v (shake π) sk msg ctx random
    let sign := fun cache =>
      Construction.sign v (shake π) (operations p.n width) bits cache h sk msg ctx dst random
    ∃ saved, (Effects.prepare (shake π) v sk buf).1 = some saved ∧
      sign none = some sig.toList ∧ sign (some saved) = some sig.toList ∧
      Verify.verify h bits (verifyingKey sk).toList msg ctx sig.toList = true

theorem signing (construction : Construction.Contract p) (batch : Ordered p) : Signing p := by
  obtain ⟨v,proved⟩ := construction
  refine ⟨v, ?_⟩
  intro width lanes π m little project calls bits wide bytes sk buf msg ctx dst random
    checked size short len
  obtain ⟨_,_,ready,signed⟩ := proved (shake π) _ (ordered_ops batch lanes)
  obtain ⟨saved,prepared⟩ := Option.isSome_iff_exists.mp ((ready bytes sk buf size).mp checked).2
  have run := signed _ (hash_contract π m batch lanes little project calls) bits wide bytes sk
  have ordinary := run none msg ctx dst random checked trivial short len
  have cached := run (some saved) msg ctx dst random checked ⟨buf,prepared⟩ short len
  exact ⟨saved,prepared,ordinary.1,cached.1,ordinary.2⟩

end Dsa.Native.Slh.Batch

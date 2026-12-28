module
public import Dsa.Native.SlhLiveWots

@[expose] public section
namespace Dsa.Native.Slh.Live
open LeanCrypto Wire Engine LeanCrypto.Shake
variable {n width : Nat}

abbrev Rows (n : Nat) := List (Nat × ForsPart n)

def rowNodes (r : Nat × ForsPart n) : Path n := r.2.1 :: r.2.2

/-- For arbitrary full-length signatures these rows are exactly the
    original FORS bytes, including the last incomplete SIMD group. -/
theorem wire_prefix {p : SlhParams} (v : Supported p) (sig : Field (RustSlh.signatureLen p)) :
    let rest := sig.toList.drop p.n
    let fs := (Verify.parts p rest).1
    (fs.map writeFors).flatten = rest.take (forsBytes p) := by
  let rest := sig.toList.drop p.n
  let fs := (Verify.parts p rest).1
  have shape := Verify.consume v sig
  have nrows : fs.length = p.forsTrees := shape.2.1
  have size : (fs.map writeFors).flatten.length = forsBytes p := by
    have eq : ∀ bs ∈ fs.map writeFors, bs.length = (p.forsHeight+1)*p.n := by
      intro bs hb
      obtain ⟨part,mem,rfl⟩ := List.mem_map.mp hb
      rw [writeFors, nodes_length, List.length_cons, shape.2.2.2.1 part mem]
    rw [fields_length _ _ eq,List.length_map,nrows,forsBytes]
    ac_rfl
  have same := shape.2.2.2.2.2.1
  change (fs.map writeFors).flatten ++ _ = rest at same
  change (fs.map writeFors).flatten = rest.take (forsBytes p)
  exact (List.take_left' size).symm.trans (congrArg (List.take (forsBytes p)) same)

/-- chunks_exact(WIDTH * stride) and its remainder start at these byte
    offsets. This also covers a count smaller than the machine width. -/
theorem group_bytes {p : SlhParams} (v : Supported p) (sig : Field (RustSlh.signatureLen p))
    (first count : Nat) (fit : first+count ≤ p.forsTrees) :
    let rest := sig.toList.drop p.n
    let fs := (Verify.parts p rest).1
    (((fs.drop first).take count).map writeFors).flatten =
      ((rest.take (forsBytes p)).drop (first * forsStride p)).take (count * forsStride p) := by
  let fs := (Verify.parts p (sig.toList.drop p.n)).1
  let enc (xs : List (ForsPart p.n)) := (xs.map writeFors).flatten
  have shape := Verify.consume v sig
  have size : fs.length = p.forsTrees := shape.2.1
  have cut (xs : List (ForsPart p.n)) (sub : ∀ r ∈ xs, r ∈ fs) (k : Nat) (hk : k ≤ xs.length) :
      (enc xs).take (k * forsStride p) = enc (xs.take k) ∧
      (enc xs).drop (k * forsStride p) = enc (xs.drop k) := by
    have len : (enc (xs.take k)).length = k * forsStride p := by
      have eq : ∀ bs ∈ (xs.take k).map writeFors, bs.length = forsStride p := by
        intro bs hb
        obtain ⟨r,mem,rfl⟩ := List.mem_map.mp hb
        have h := shape.2.2.2.1 r (sub r (List.mem_of_mem_take mem))
        simp [writeFors,nodes_length,h,forsStride,Nat.add_comm]
      unfold enc
      rw [fields_length _ _ eq,List.length_map,
        List.length_take,Nat.min_eq_left hk,Nat.mul_comm]
    have join : enc xs = enc (xs.take k) ++ enc (xs.drop k) := by
      simp only [enc, ← List.flatten_append, ← List.map_append, List.take_append_drop]
    rw [join]
    exact ⟨List.take_left' len,List.drop_left' len⟩
  change enc ((fs.drop first).take count) = _
  rw [← wire_prefix v sig,(cut fs (fun _ h => h) first (by omega)).2]
  exact (cut _ (fun _ h => List.mem_of_mem_drop h) count (by simp [size]; omega)).1.symm

/-- The consecutive nodes are a lossless view of the actual FORS rows. -/
theorem flat_wire (rows : Rows n) (positive : 0 < n) :
    read n ((rows.map fun r => writeFors r.2).flatten) = rows.flatMap rowNodes := by
  have bytes : (rows.map fun r => writeFors r.2).flatten = nodes (rows.flatMap rowNodes) := by
    induction rows with
    | nil => rfl
    | cons row rest ih =>
      rw [List.map_cons, List.flatten_cons, ih, List.flatMap_cons]
      simp [writeFors, nodes, rowNodes]
  rw [bytes,read_nodes _ positive]

theorem stride (height : Nat) (rows : Rows n) (shape : ∀ r ∈ rows, r.2.2.length = height)
    (i level : Nat) (lane : i < rows.length) (within : level ≤ height) :
    let pos := i*(height+1)+level
    pos < (rows.flatMap rowNodes).length ∧
    (rows.flatMap rowNodes)[pos]? = (rowNodes rows[i])[level]? := by
  induction rows generalizing i with
  | nil => simp at lane
  | cons r rest ih =>
    have len : (rowNodes r).length = height+1 := by simp [rowNodes,shape r (by simp)]
    dsimp only
    rw [List.flatMap_cons,List.length_append,len]
    cases i with
    | zero =>
      rw [Nat.zero_mul,Nat.zero_add,List.getElem?_append_left (by omega)]
      exact ⟨by omega,rfl⟩
    | succ i =>
      obtain ⟨lt,eq⟩ := ih (fun x hx => shape x (List.mem_cons_of_mem _ hx)) i (by simpa using lane)
      rw [Nat.succ_mul,List.getElem?_append_right (by omega),len,
        show i*(height+1)+(height+1)+level-(height+1) = i*(height+1)+level by omega]
      exact ⟨by omega,eq⟩

variable (π : State → State) (m : Batch.Machine width)
  (pk : Field n) (tree leaf : Nat)

def parent (level i : Nat) (lr : Field n × Field n) : Field n :=
  node (Batch.shake π) n pk.toList 0 tree RustSlhApi.forsTree leaf level i
    (lr.1.toList ++ lr.2.toList)

def climb (index : Fin width → Nat) (readAt : Fin width → Nat → Field n) :
    Nat → Nat → (Fin width → Field n) → Fin width → Field n
  | 0, _, nodes => nodes
  | fuel+1, level, nodes =>
    let addr := fun j => address 0 tree RustSlhApi.forsTree leaf (level+1) (index j >>> (level+1))
    let siblings := fun j => readAt j (level+1)
    let even := fun j => (index j >>> level) &&& 1 = 0
    let left := fun j => if even j then nodes j else siblings j
    let right := fun j => if even j then siblings j else nodes j
    let next := fun j => Batch.tweak π m (.packed pk addr left (some right) j)
    climb index readAt fuel (level+1) next

def group (height : Nat) (rs : Rows n) : Path n :=
  let words := read n ((rs.map fun r => writeFors r.2).flatten)
  let readAt := fun (j : Fin width) level => words.getD (j.val*(height+1)+level) (Vector.replicate n 0)
  let idx := fun (j : Fin width) => ((rs.map Prod.fst).getD j.val 0)
  let addr := fun j => address 0 tree RustSlhApi.forsTree leaf 0 (idx j)
  let first := fun j => Batch.tweak π m (.packed pk addr (fun k => readAt k 0) none j)
  List.ofFn (climb π m pk tree leaf idx readAt height 0 first)

def scalar (r : Nat × ForsPart n) :=
  let start := node (Batch.shake π) n pk.toList 0 tree RustSlhApi.forsTree leaf 0 r.1 r.2.1.toList
  RustSlhApi.climb (parent π pk tree leaf) 0 r.1 start r.2.2

def groups (height : Nat) : Nat → Rows n → Path n
  | 0, rest => rest.map (scalar π pk tree leaf)
  | k+1, rs => group π m pk tree leaf height (rs.take width) ++
      groups height k (rs.drop width)

variable {p : SlhParams} (batch : Batch.Ordered p) (lanes : width = 2 ∨ width = 4)
  (ok : Batch.Contract m π)
include batch lanes ok

theorem climb_eq (seed : Field p.n) (index : Fin width → Nat)
    (readAt : Fin width → Nat → Field p.n) (j : Fin width)
    (path : Path p.n) (level : Nat) (ns : Fin width → Field p.n)
    (load : ∀ i, (hi : i < path.length) → readAt j (level+i+1) = path[i]) :
    climb π m seed tree leaf index readAt path.length level ns j =
      RustSlhApi.climb (parent π seed tree leaf) level (index j >>> level) (ns j) path := by
  induction path generalizing level ns with
  | nil => rfl
  | cons a rest ih =>
    have first := load 0 (by simp)
    simp only [Nat.add_zero,List.getElem_cons_zero] at first
    have later (i : Nat) (hi : i < rest.length) : readAt j (level+1+i+1) = rest[i] := by
      rw [show level+1+i+1 = level+(i+1)+1 by omega]
      exact load (i+1) (by simpa)
    rw [List.length_cons,climb,RustSlhApi.climb,ih _ _ later,Nat.shiftRight_add]
    rw [Batch.tweak_eq π m batch lanes ok]
    simp only [first,Batch.rightBytes,Option.map_some,Option.getD_some,parent,node,
      List.append_assoc,Nat.shiftRight_add]
    split <;> rfl

theorem group_eq (seed : Field p.n) (pos : 0 < p.n) (height : Nat) (rs : Rows p.n)
    (size : rs.length = width) (shape : ∀ r ∈ rs, r.2.2.length = height) :
    group π m seed tree leaf height rs = rs.map (scalar π seed tree leaf) := by
  unfold group
  rw [flat_wire _ pos]
  apply List.ext_getElem
  · simp [size]
  intro i hi _
  simp only [List.length_ofFn] at hi
  have lane : i < rs.length := by omega
  have len := shape rs[i] (List.getElem_mem ..)
  have load (k : Nat) (hk : k ≤ height) :
      (rs.flatMap rowNodes).getD (i*(height+1)+k) (Vector.replicate p.n 0) =
        (rowNodes rs[i])[k]'(by simp [rowNodes,len]; omega) := by
    rw [List.getD_eq_getElem?_getD,(stride height rs shape i k lane hk).2,
      List.getElem?_eq_getElem (by simp [rowNodes,len]; omega)]
    rfl
  have later (k : Nat) (hk : k < rs[i].2.2.length) :
      (rs.flatMap rowNodes).getD (i*(height+1)+(0+k+1)) (Vector.replicate p.n 0)
        = rs[i].2.2[k] := by
    rw [Nat.zero_add,load _ (by omega)]
    rfl
  rw [List.getElem_ofFn,List.getElem_map]
  have projected := fun ns => climb_eq π m tree leaf batch lanes ok seed
    (fun j => (rs.map Prod.fst).getD j.val 0)
    (fun j k => (rs.flatMap rowNodes).getD (j.val*(height+1)+k) (Vector.replicate p.n 0))
    ⟨i,hi⟩ rs[i].2.2 0 ns later
  rw [len] at projected
  rw [projected]
  simp only [Nat.shiftRight_zero, Batch.tweak_eq π m batch lanes ok,load 0 (Nat.zero_le _)]
  simp [scalar,rowNodes,node,List.getD_eq_getElem?_getD,lane,Batch.rightBytes]

theorem groups_eq (seed : Field p.n) (pos : 0 < p.n) (height k : Nat) (rs : Rows p.n)
    (bound : width*k ≤ rs.length) (shape : ∀ r ∈ rs, r.2.2.length = height) :
    groups π m seed tree leaf height k rs = rs.map (scalar π seed tree leaf) := by
  induction k generalizing rs with
  | zero => rfl
  | succ k ih =>
    rw [Nat.mul_succ] at bound
    rw [groups,group_eq π m tree leaf batch lanes ok seed pos _ _ (by simp; omega)
      (fun r hr => shape _ (List.mem_of_mem_take hr)),
      ih _ (by simp; omega) (fun r hr => shape _ (List.mem_of_mem_drop hr)),
      ← List.map_append,List.take_append_drop]

omit batch lanes ok
def hashes (p : SlhParams) : Verify.Hashes p where
  stream := Batch.stream π
  tweak seed addr data := Batch.stream π [seed,addr.bytes,data] p.n

theorem hash_ok : Verify.HashContract (hashes π p) (Batch.shake π) := by
  refine ⟨Batch.stream_eq π, ?_⟩
  intro seed addr data
  simp [hashes, Batch.stream_eq, List.append_assoc]

def layers (simd : Bool) (bits : Nat) (seed : Field p.n) :
    Nat → Nat → Nat → Field p.n → List (XmssPart p.n) → Field p.n
  | _, _, _, node, [] => node
  | level, subtree, target, node, part :: rest =>
    let start := recover π m level subtree target simd seed node part.1
    let up := fun height i (lr : Field p.n × Field p.n) =>
      (hashes π p).tweak seed.toList (address level subtree RustSlhApi.tree 0 height i)
        (lr.1.toList ++ lr.2.toList)
    let root := RustSlhApi.climb up 0 target start part.2
    let (next, key) := RustSlhApi.ascend bits p.xmssHeight subtree
    layers simd bits seed (level+1) next key root rest

include batch lanes in
theorem layers_eq (size : p.n = 16 ∨ p.n = 32) (simd : Bool)
    (machine : simd → Batch.Contract m π) (bits : Nat) (seed : Field p.n)
    (level subtree target : Nat) (node : Field p.n)
    (xs : List (XmssPart p.n)) (shape : ∀ part ∈ xs, part.1.length = 2*p.n+3) :
    layers (p := p) π m simd bits seed level subtree target node xs =
      Verify.layers (hashes π p) bits seed.toList level subtree target node xs := by
  induction xs generalizing level subtree target node with
  | nil => rfl
  | cons part rest ih =>
    rw [layers, Verify.layers, recover_eq π m level subtree target batch lanes simd machine _ _ _
      size (shape part (by simp)),Verify.recover_eq (hashes π p) (Batch.shake π) (hash_ok π)]
    exact ih _ _ _ _ (fun r h => shape r (List.mem_cons_of_mem _ h))

def roots (simd : Bool) (seed : Field p.n) (ix : Indices) (fs : List (ForsPart p.n)) :=
  let work := ix.targets.zip fs
  let k := if simd then ix.targets.length/width else 0
  let ns := groups π m seed ix.tree ix.leaf p.forsHeight k work
  (hashes π p).stream [seed.toList,
    (address 0 ix.tree RustSlhApi.forsRoots ix.leaf 0 0).bytes,nodes ns] p.n

include batch lanes in
theorem roots_eq (pos : 0 < p.n) (simd : Bool)
    (machine : simd → Batch.Contract m π) (seed : Field p.n) (ix : Indices)
    (fs : List (ForsPart p.n)) (len : ix.targets.length = fs.length)
    (shape : ∀ r ∈ fs, r.2.length = p.forsHeight) :
    roots (p := p) π m simd seed ix fs =
      Verify.forestRoot (hashes π p) seed.toList ix fs := by
  have bound : width * (if simd then ix.targets.length / width else 0) ≤
      (ix.targets.zip fs).length := by
    simp only [List.length_zip,len,Nat.min_self]
    split
    · exact Nat.mul_div_le _ _
    · simp
  have result : groups π m seed ix.tree ix.leaf p.forsHeight
      (if simd then ix.targets.length / width else 0) (ix.targets.zip fs) =
        (ix.targets.zip fs).map (scalar π seed ix.tree ix.leaf) := by
    cases simd with
    | false => rfl
    | true =>
      exact groups_eq π m ix.tree ix.leaf batch lanes (machine rfl) seed pos _ _ _ bound
        (fun x h => shape _ (List.of_mem_zip h).2)
  rw [roots,result]
  simp only [Verify.forestRoot, List.zip,List.map_zipWith, (hash_ok π (p := p)).tweak]
  rfl

def verify (p : SlhParams) (simd : Bool) (bits : Nat) (pk msg ctx sig : Bytes) : Bool :=
  if RustSlhApi.verifierGuard p pk ctx sig then
    let seed := (parse p.n (pk.take p.n)).getD (Vector.replicate p.n 0)
    let ix := Verify.paths (hashes π p) bits (sig.take p.n) pk msg ctx
    let (fs,xs) := Verify.parts p (sig.drop p.n)
    let fors := roots (p := p) π m simd seed ix fs
    let root := layers (p := p) π m simd bits seed 0 ix.tree ix.leaf fors xs
    RustSlhApi.compareRoot root pk
  else false

include batch lanes in
theorem verify_eq (v : Supported p) (size : p.n = 16 ∨ p.n = 32)
    (simd : Bool) (machine : simd → Batch.Contract m π) (bits : Nat) (pk msg ctx sig : Bytes) :
    verify π m p simd bits pk msg ctx sig =
      Verify.verify (hashes π p) bits pk msg ctx sig := by
  have key (guard : RustSlhApi.verifierGuard p pk ctx sig = true) :
      (pk.take p.n).length = p.n := by
    have len := ((Verify.guards p pk ctx sig).mp guard).2.1
    simp [len]; omega
  rw [verify, Verify.verify]
  split
  · next guard =>
    have exactLen := ((Verify.guards p pk ctx sig).mp guard).2.2
    let raw : Field (RustSlh.signatureLen p) := ⟨sig.toArray, by simp [exactLen]⟩
    have parsed := Verify.consume v raw
    simp only [raw, Vector.toList_mk] at parsed
    obtain ⟨_,fl,_,fs,xs,_⟩ := parsed
    let seed := (parse p.n (pk.take p.n)).getD (Vector.replicate p.n 0)
    have same : seed.toList = pk.take p.n := by simp [seed,parse,key guard]
    dsimp only
    rw [layers_eq π m batch lanes size simd machine _ seed _ _ _ _ _ (fun r h => (xs r h).1),
      roots_eq π m batch lanes v.positive simd machine seed _ _ _ fs,same]
    simp [Verify.paths,fl]
  · rfl

def Selected (p : SlhParams) : Prop :=
  ∃ v : Supported p, ∀ (x86 sse avx : Bool) (π : State → State) (m : Batch.Machine (laneWidth avx)),
    ((batchWidth x86 sse avx).isSome → Batch.Contract m π) → ∀ bits, 32 ≤ bits → ∀ pk msg ctx sig,
      verify π m p (batchWidth x86 sse avx).isSome bits pk msg ctx sig = true ↔
        ∃ key : Dsa.Slh.Public p.n, RustSlhApi.importBytes (2*p.n) pk = .ok key ∧
          Dsa.Slh.verifyWithContext (engine (Batch.shake π) v) key msg ctx sig = true

theorem selected (source : Verify.Source p) (size : p.n = 16 ∨ p.n = 32) :
    Selected p := by
  obtain ⟨v,proof⟩ := source
  refine ⟨v,?_⟩
  intro x86 sse avx perm kernel valid bits wide pk msg ctx sig
  have lanes : laneWidth avx = 2 ∨ laneWidth avx = 4 := by cases avx <;> decide
  rw [verify_eq perm kernel (Batch.ordered p size) lanes v size _ valid]
  exact proof _ _ (hash_ok perm) bits wide pk msg ctx sig

end Dsa.Native.Slh.Live

module
public import RustCrypto.Signing.Cached.Core
public import RustCrypto.Signing.Parallel.Finish
public import RustCrypto.Signing.Parallel.Plan
public import RustCrypto.Signing.Parallel.Workers
public import RustCrypto.Signing.Parallel.Counter
public import RustCrypto.Signing.Parallel.Window
public import RustCrypto.Signing.Parallel.Wots
public import RustCrypto.Signing.Parallel.Fors
public import RustCrypto.Signing.Parallel.Forest.Core
public import RustCrypto.Signing.Parallel.Partition
public import RustCrypto.Signing.Parallel.Preparation
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelComposition
open RustCrypto.WotsChain RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open EthLib.Cryptography.Sphincs (Layer OtsKey)
set_option maxHeartbeats 1500000
set_option maxRecDepth 8192

/-- This is an explicit functional executor boundary, not a verification of its thread runtime. -/
def IndexedExecutorContract {ι α : Type} [DecidableEq ι]
    (task initial actual : ι → α) (completed : List ι) : Prop :=
  (∀ i, i ∈ completed) ∧ actual = ParallelSchedule.runIndexed task initial completed

theorem indexed_results {ι α : Type} [DecidableEq ι]
    (task initial actual : ι → α) (completed : List ι)
    (executor : IndexedExecutorContract task initial actual completed) : actual = task := by
  rw [executor.2]
  exact ParallelSchedule.runIndexed_eq_of_coverage task initial completed executor.1

def index (digest : Aeneas.Std.Array U8 34#usize) : Nat :=
  EthLib.Cryptography.Sphincs.digestIndex (ForsDigest.nativeDigest digest)

def stageMessage (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) : Layer → EthLib.Cryptography.Sphincs.Digest
  | .bottom => (ForsSigning.canonicalSign seed secret (index digest) digest).2
  | .middle => EthLib.Cryptography.Sphincs.treeRoot EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
      (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret))
      .bottom (OtsKey.ofIndex .bottom (index digest)).tree
  | .top => EthLib.Cryptography.Sphincs.treeRoot EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
      (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret))
      .middle (OtsKey.ofIndex .middle (index digest)).tree

def choice (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) (limit : Nat) (layer : Layer) :=
  EthLib.Cryptography.Sphincs.Internal.findCounter EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
    (OtsKey.ofIndex layer (index digest)) (stageMessage seed secret digest layer) 0 limit

def PiecesCorrect (pieces : ParallelFinish.Pieces) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) (limit : Nat) : Prop :=
  ∀ layer : Layer,
    match choice seed secret digest limit layer with
    | none => (pieces.val[layer.toNat]!).1 = false
    | some selected => (pieces.val[layer.toNat]!).1 = true ∧
        FullSign.nativeBytes (pieces.val[layer.toNat]!).2.val =
          FullSign.wotsBytes seed secret (OtsKey.ofIndex layer (index digest)) selected

def PathsCorrect (paths : ParallelFinish.Paths) (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) : Prop :=
  ∀ layer : Layer,
    FullSign.nativeBytes (Writer.headBytes (paths.val[layer.toNat]!) layer.height) =
      FullSign.pathBytes seed secret (OtsKey.ofIndex layer (index digest))

theorem next_bottom (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) (message : EthLib.Cryptography.Sphincs.Digest) :
    FullSign.nextMessage seed secret (OtsKey.ofIndex .bottom (index digest)) message =
      stageMessage seed secret digest .middle := by
  simp [FullSign.nextMessage,stageMessage,OtsKey.ofIndex]

theorem next_middle (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) (message : EthLib.Cryptography.Sphincs.Digest) :
    FullSign.nextMessage seed secret (OtsKey.ofIndex .middle (index digest)) message =
      stageMessage seed secret digest .top := by
  simp [FullSign.nextMessage,stageMessage,OtsKey.ofIndex]

theorem run_stages_choices (seed : Node) (secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) (limit : Nat) (written : List UInt8) :
    FullSign.runStages seed secret (index digest) limit FullSign.stages
      (stageMessage seed secret digest .bottom) written =
      match choice seed secret digest limit .bottom with
      | none => .error 0
      | some bottom =>
        match choice seed secret digest limit .middle with
        | none => .error 1
        | some middle =>
          match choice seed secret digest limit .top with
          | none => .error 2
          | some top => .ok (written ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .bottom (index digest)) bottom ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .bottom (index digest)) ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .middle (index digest)) middle ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .middle (index digest)) ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .top (index digest)) top ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .top (index digest))) := by
  cases hb : choice seed secret digest limit .bottom <;>
    cases hm : choice seed secret digest limit .middle <;>
      cases ht : choice seed secret digest limit .top <;>
        simp_all [FullSign.stages,FullSign.runStages,choice,stageMessage,FullSign.nextMessage,OtsKey.ofIndex,Layer.toNat,List.append_assoc]

theorem native_bytes_append (left right : List U8) :
    FullSign.nativeBytes (left ++ right) = FullSign.nativeBytes left ++ FullSign.nativeBytes right := by
  exact List.map_append ..

theorem layer_bytes (pieces : ParallelFinish.Pieces) (paths : ParallelFinish.Paths)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (digest : Aeneas.Std.Array U8 34#usize)
    (layer : Layer) (selected : UInt32 × EthLib.Cryptography.Sphincs.Codeword)
    (hwots : FullSign.nativeBytes (pieces.val[layer.toNat]!).2.val =
      FullSign.wotsBytes seed secret (OtsKey.ofIndex layer (index digest)) selected)
    (hpath : PathsCorrect paths seed secret digest) :
    FullSign.nativeBytes (ParallelFinish.layerBytes pieces paths layer) =
      FullSign.wotsBytes seed secret (OtsKey.ofIndex layer (index digest)) selected ++
        FullSign.pathBytes seed secret (OtsKey.ofIndex layer (index digest)) := by
  change FullSign.nativeBytes ((pieces.val[layer.toNat]!).2.val ++
    Writer.headBytes (paths.val[layer.toNat]!) layer.height) = _
  rw [FullSign.nativeBytes,List.map_append]
  exact congrArg₂ List.append hwots (hpath layer)

/-- Three independent canonical WOTS results assemble to the same sequential bounded signer. -/
theorem assembly_sign_from_digest (rho : Node) (forest : Aeneas.Std.Array U8 4224#usize)
    (pieces : ParallelFinish.Pieces) (paths : ParallelFinish.Paths) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (digest : Aeneas.Std.Array U8 34#usize) (limit : Nat)
    (hforest : FullSign.nativeBytes forest.val =
      (EthLib.Cryptography.Sphincs.encodeFors (ForsSigning.canonicalSign seed secret (index digest) digest).1).data.toList)
    (hpieces : PiecesCorrect pieces seed secret digest limit) (hpaths : PathsCorrect paths seed secret digest) :
    (ParallelFinish.assembly rho forest pieces paths).map FullSign.nativeBytes =
      FullSign.signFromDigest seed secret digest rho limit := by
  have hprefix : FullSign.nativeBytes (rho.val ++ forest.val) =
      FullSign.initialBytes seed secret (index digest) digest rho := by
    rw [native_bytes_append]
    rw [hforest]
    unfold FullSign.initialBytes
    rw [native_node_list]
    rfl
  rw [ParallelFinish.assembly_first_failure]
  unfold FullSign.signFromDigest
  change _ = FullSign.runStages seed secret (index digest) limit FullSign.stages
    (stageMessage seed secret digest .bottom) (FullSign.initialBytes seed secret (index digest) digest rho)
  rw [run_stages_choices]
  have hbottom := hpieces Layer.bottom
  have hmiddle := hpieces Layer.middle
  have htop := hpieces Layer.top
  simp only [Layer.toNat] at hbottom hmiddle htop
  rw [getElem!_pos _ 0 (by scalar_tac)] at hbottom
  rw [getElem!_pos _ 1 (by scalar_tac)] at hmiddle
  rw [getElem!_pos _ 2 (by scalar_tac)] at htop
  cases hb : choice seed secret digest limit .bottom with
  | none =>
    simp only [hb] at hbottom
    simp [hbottom,Except.map]
  | some bottom =>
    simp only [hb] at hbottom
    have bb := layer_bytes pieces paths seed secret digest .bottom bottom
      (by simpa only [Layer.toNat,getElem!_pos pieces.val 0 (by scalar_tac)] using hbottom.2) hpaths
    cases hm : choice seed secret digest limit .middle with
    | none =>
      simp only [hm] at hmiddle
      simp [hbottom.1,hmiddle,Except.map]
    | some middle =>
      simp only [hm] at hmiddle
      have bm := layer_bytes pieces paths seed secret digest .middle middle
        (by simpa only [Layer.toNat,getElem!_pos pieces.val 1 (by scalar_tac)] using hmiddle.2) hpaths
      cases ht : choice seed secret digest limit .top with
      | none =>
        simp only [ht] at htop
        simp [hbottom.1,hmiddle.1,htop,Except.map]
      | some top =>
        simp only [ht] at htop
        have bt := layer_bytes pieces paths seed secret digest .top top
          (by simpa only [Layer.toNat,getElem!_pos pieces.val 2 (by scalar_tac)] using htop.2) hpaths
        have hbytes : FullSign.nativeBytes (rho.val ++ forest.val ++
            ParallelFinish.layerBytes pieces paths .bottom ++ ParallelFinish.layerBytes pieces paths .middle ++
            ParallelFinish.layerBytes pieces paths .top) =
            FullSign.initialBytes seed secret (index digest) digest rho ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .bottom (index digest)) bottom ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .bottom (index digest)) ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .middle (index digest)) middle ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .middle (index digest)) ++
              FullSign.wotsBytes seed secret (OtsKey.ofIndex .top (index digest)) top ++
              FullSign.pathBytes seed secret (OtsKey.ofIndex .top (index digest)) := by
          rw [native_bytes_append,native_bytes_append,native_bytes_append,hprefix,bb,bm,bt]
          simp only [List.append_assoc]
        simpa [hbottom.1,hmiddle.1,htop.1,Except.map] using
          congrArg (fun bytes : List UInt8 => (Except.ok bytes : Except Nat (List UInt8))) hbytes

theorem native_finish_result (out : core.result.Result (Aeneas.Std.Array U8 7740#usize) lean_sphincs.signing.SignError) :
    FullSign.nativeResult out = (ParallelFinish.sourceResult out).map FullSign.nativeBytes := by
  cases out with
  | Ok bytes => rfl
  | Err error => cases error; rfl

theorem path_bytes_of_values (path : ParallelXmss.Path) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey)
    (hpath : (path.val.take key.layer.height).map nativeNode = (FullSign.pathValues seed secret key).toList) :
    FullSign.nativeBytes (Writer.headBytes path key.layer.height) = FullSign.pathBytes seed secret key := by
  unfold FullSign.nativeBytes Writer.headBytes FullSign.pathBytes
  have hf := congrArg (List.flatMap Vector.toList) hpath
  simpa only [List.map_flatMap,List.flatMap_map,native_node_list] using hf

theorem xmss_path_values (path : ParallelXmss.Path) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey) (hheight : key.layer.height = 8)
    (hpath : ParallelXmss.pathValid path seed secret key.layer key.tree key.leaf 8) :
    (path.val.take key.layer.height).map nativeNode = (FullSign.pathValues seed secret key).toList := by
  unfold FullSign.pathValues EthLib.Cryptography.Sphincs.path EthLib.Cryptography.Merkle.path
  rw [RustCrypto.MerklePath.siblings_list,hheight]
  apply List.ext_getElem
  · simp only [List.length_map,List.length_take,List.length_ofFn]
    have hs : path.val.length = 10 := by simp
    omega
  · intro level hleft hright
    have hl : level < 8 := by simpa only [List.length_ofFn] using hright
    rw [List.getElem_map,List.getElem_take,List.getElem_ofFn]
    have h := hpath level hl
    rw [Aeneas.Std.Array.getElem!_Nat_eq,getElem!_pos path.val level (by scalar_tac)] at h
    simpa only [ParallelXmss.value,EthLib.Cryptography.Sphincs.node,EthLib.Cryptography.Merkle.node,Nat.zero_add] using h

theorem xmss_path_bytes (path : ParallelXmss.Path) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey) (hheight : key.layer.height = 8)
    (hpath : ParallelXmss.pathValid path seed secret key.layer key.tree key.leaf 8) :
    FullSign.nativeBytes (Writer.headBytes path key.layer.height) = FullSign.pathBytes seed secret key := by
  exact path_bytes_of_values path seed secret key (xmss_path_values path seed secret key hheight hpath)

theorem step_word_value (n : Nat) (bound : n < 4294967296) : (stepWord n).val = n := by
  change n % 4294967296 = n
  exact Nat.mod_eq_of_lt bound

/-- This trace records indexed subtree calls and the adapter's concrete root/path routing. -/
structure LowerTrace (publicKey : Aeneas.Std.Array U8 32#usize)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey) (hleaf : key.leaf < 256) where
  task : Fin 16 → Node × ParallelXmss.Path
  initial : Fin 16 → Node × ParallelXmss.Path
  actual : Fin 16 → Node × ParallelXmss.Path
  completed : List (Fin 16)
  executor : IndexedExecutorContract task initial actual completed
  calls : ∀ i : Fin 16,
    lean_sphincs.signing_tasks.xmss_subtree publicKey secret (stepWord key.layer.toNat)
      (treeWord key.tree) (stepWord i.val) (stepWord key.leaf) = .ok (task i)
  roots : ParallelXmss.Roots
  rootsRouting : ∀ i : Fin 16, roots[i.val]! = (actual i).1
  finished : Node × ParallelXmss.Path
  finishCall : lean_sphincs.signing_tasks.xmss_finish publicKey (stepWord key.layer.toNat)
    (treeWord key.tree) roots (stepWord key.leaf)
    (actual ⟨key.leaf/16,by omega⟩).2 = .ok finished

theorem lower_trace_spec (publicKey : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey) (hleaf : key.leaf < 256)
    (hheight : key.layer.height = 8) (hseed : publicKey.val.take 16 = seed.val)
    (trace : LowerTrace publicKey secret key hleaf) :
    nativeNode trace.finished.1 = EthLib.Cryptography.Sphincs.treeRoot EthLib.Cryptography.Sphincs.hashId
      (nativeNode seed)
      (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret))
      key.layer key.tree ∧
    FullSign.nativeBytes (Writer.headBytes trace.finished.2 key.layer.height) = FullSign.pathBytes seed secret key := by
  have scheduled := indexed_results trace.task trace.initial trace.actual trace.completed trace.executor
  have hl : (stepWord key.leaf).val = key.leaf := step_word_value _ (by omega)
  have hroots : ∀ j < 16, nativeNode (trace.roots[j]!) = ParallelXmss.value seed secret key.layer key.tree 4 j := by
    intro j hj
    have hi : (stepWord j).val = j := step_word_value _ (by omega)
    have proof := ParallelWorkers.xmss_subtree_ethlib_spec publicKey seed secret key.layer key.tree
      (stepWord j) (stepWord key.leaf) hseed (by omega)
    rw [trace.calls ⟨j,hj⟩] at proof
    simp only [WP.spec_ok] at proof
    rw [trace.rootsRouting ⟨j,hj⟩,scheduled]
    simpa only [hi] using proof.1
  have selected := ParallelWorkers.selected_xmss_subtree_ethlib_spec publicKey seed secret key.layer key.tree
    (stepWord (key.leaf/16)) (stepWord key.leaf) hseed (by omega)
    (by rw [hl,step_word_value _ (by omega)])
  rw [trace.calls ⟨key.leaf/16,by omega⟩] at selected
  simp only [WP.spec_ok] at selected
  have hpath : ParallelXmss.pathValid (trace.actual ⟨key.leaf/16,by omega⟩).2 seed secret
      key.layer key.tree (stepWord key.leaf).val 4 := by
    rw [scheduled]
    exact selected.2
  have finish := ParallelXmss.xmss_finish_ethlib_spec publicKey seed secret key.layer key.tree trace.roots
    (stepWord key.leaf) (trace.actual ⟨key.leaf/16,by omega⟩).2 hseed (by omega) hroots hpath
  rw [trace.finishCall] at finish
  simp only [WP.spec_ok] at finish
  constructor
  · simpa only [ParallelXmss.value,EthLib.Cryptography.Sphincs.treeRoot,EthLib.Cryptography.Sphincs.node,
      EthLib.Cryptography.Merkle.node,EthLib.Cryptography.Merkle.root,hheight] using finish.1
  · apply xmss_path_bytes trace.finished.2 seed secret key hheight
    simpa only [hl] using finish.2.1

structure ForestTrace (publicKey secret : Aeneas.Std.Array U8 32#usize)
    (digest : Aeneas.Std.Array U8 34#usize) where
  task : Fin 24 → Node × Aeneas.Std.Array U8 176#usize
  initial : Fin 24 → Node × Aeneas.Std.Array U8 176#usize
  actual : Fin 24 → Node × Aeneas.Std.Array U8 176#usize
  completed : List (Fin 24)
  executor : IndexedExecutorContract task initial actual completed
  calls : ∀ i : Fin 24,
    lean_sphincs.signing_tasks.fors_tree publicKey secret
      (treeWord (OtsKey.ofIndex .bottom (index digest)).tree)
      (stepWord (OtsKey.ofIndex .bottom (index digest)).leaf) digest (Usize.ofNat i.val (by scalar_tac)) = .ok (task i)
  trees : ParallelForest.Trees
  routing : ∀ i : Fin 24, trees[i.val]! = actual i
  finished : Node × Aeneas.Std.Array U8 4224#usize
  finishCall : lean_sphincs.signing_tasks.fors_finish publicKey
    (treeWord (OtsKey.ofIndex .bottom (index digest)).tree)
    (stepWord (OtsKey.ofIndex .bottom (index digest)).leaf) trees = .ok finished

theorem forest_trace_spec (publicKey : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (digest : Aeneas.Std.Array U8 34#usize)
    (hseed : publicKey.val.take 16 = seed.val) (trace : ForestTrace publicKey secret digest) :
    nativeNode trace.finished.1 = stageMessage seed secret digest .bottom ∧
    FullSign.nativeBytes trace.finished.2.val =
      (EthLib.Cryptography.Sphincs.encodeFors (ForsSigning.canonicalSign seed secret (index digest) digest).1).data.toList := by
  have scheduled := indexed_results trace.task trace.initial trace.actual trace.completed trace.executor
  have inputs : ParallelForest.InputsCorrect trace.trees seed secret (index digest) digest := by
    intro i
    have hi : (Usize.ofNat i.val (by scalar_tac)).val = i.val := by scalar_tac
    have proof := ParallelFors.fors_tree_ethlib_spec publicKey seed secret digest (index digest)
      (Usize.ofNat i.val (by scalar_tac)) (by rw [hi]; exact i.isLt) hseed
    rw [trace.calls i] at proof
    simp only [WP.spec_ok] at proof
    rw [trace.routing i,scheduled]
    have hfin : (⟨(Usize.ofNat i.val (by scalar_tac)).val,by rw [hi]; exact i.isLt⟩ :
        Fin EthLib.Cryptography.Sphincs.Constants.FORS_TREES) = i := Fin.ext hi
    rw [hfin] at proof
    exact proof
  have proof := ParallelForest.fors_finish_ethlib_spec publicKey trace.trees seed secret (index digest) digest hseed inputs
  rw [trace.finishCall] at proof
  simpa only [WP.spec_ok,stageMessage,ForsSigning.asBytes,FullSign.nativeBytes] using proof

/-- The primitive address trace used before each independent WOTS search. -/
def encodingAddress (publicKey : Aeneas.Std.Array U8 32#usize) (key : OtsKey) : Result Address := do
  let address ← lean_sphincs.hash.HashContext.new publicKey
  let address ← lean_sphincs.hash.HashContext.set_tree address (stepWord key.layer.toNat) (treeWord key.tree)
  lean_sphincs.hash.HashContext.set_domain address 7#u32 (stepWord key.leaf)

@[step] theorem encoding_address_spec (publicKey : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (key : OtsKey) (hseed : publicKey.val.take 16 = seed.val) :
    encodingAddress publicKey key ⦃ address => address.val.take 48 = typedKeyHead seed key 7#u32 0 0 ⦄ := by
  unfold encodingAddress
  step with ContextFrame.context_frame_spec publicKey seed hseed as ⟨address,hframe⟩
  step with ContextFrame.set_tree_frame_spec address seed .bottom key.layer 0 key.tree hframe as ⟨treeAddress,htree⟩
  step with ForsPrimitives.domain_frame_spec treeAddress seed key.layer key.tree 7#u32 (stepWord key.leaf) htree
    as ⟨out,hout⟩
  simpa only [typedKeyHead,show stepWord 0 = 0#u32 from rfl] using hout

/-- Pure worker calls use the canonical bounded windows; ordered selection is an external executor interface. -/
structure SearchTrace (address : Address) (message : Node) (limit : U64) (workers : Nat) where
  task : ParallelPartition.Interval → Option (U64 × CounterSearch.Digits) × Address
  calls : ∀ interval ∈ (ParallelPartition.windowGroups 0 limit.val workers).flatten,
    lean_sphincs.signing_tasks.find_encoding_range address message (treeWord interval.1) (treeWord interval.2) =
      .ok (task interval)
  selected : Option (U64 × CounterSearch.Digits)
  orderedSelection : selected = ParallelPartition.foldGroups (fun interval => (task interval).1)
    (ParallelPartition.windowGroups 0 limit.val workers)

theorem tree_word_value (n : Nat) (bound : n < 18446744073709551616) : (treeWord n).val = n := by
  change n % 18446744073709551616 = n
  exact Nat.mod_eq_of_lt bound

theorem search_trace_spec (address : Address) (message : Node) (limit : U64) (workers : Nat)
    (trace : SearchTrace address message limit workers) :
    trace.selected.map (fun entry => (CounterSearch.counterWord entry.1.val,entry.2)) =
      CounterSearch.search (address.val.take 48) message 0 limit.val := by
  have source : ∀ interval ∈ (ParallelPartition.windowGroups 0 limit.val workers).flatten,
      ParallelCounter.ordinalResult (trace.task interval).1 =
        ParallelCounter.search (address.val.take 48) message interval.1 (interval.2-interval.1) := by
    intro interval member
    have bounds := ParallelPartition.contiguous_member_bounds 0 limit.val
      (ParallelPartition.windowGroups 0 limit.val workers).flatten
      (ParallelPartition.windowGroups_cover 0 limit.val workers (Nat.zero_le _)) interval member
    have left : (treeWord interval.1).val = interval.1 := tree_word_value _ (by scalar_tac)
    have right : (treeWord interval.2).val = interval.2 := tree_word_value _ (by scalar_tac)
    have proof := ParallelCounter.find_encoding_range_spec address message (treeWord interval.1) (treeWord interval.2)
    rw [trace.calls interval member] at proof
    simp only [WP.spec_ok,left,right] at proof
    exact proof.1
  have gathered := ParallelPartition.source_groups_search (address.val.take 48) message 0 limit.val
    (ParallelPartition.windowGroups 0 limit.val workers) (fun interval => (trace.task interval).1)
    (ParallelPartition.windowGroups_cover 0 limit.val workers (Nat.zero_le _)) source
  rw [←trace.orderedSelection] at gathered
  have narrowed := congrArg (Option.map (fun entry => (CounterSearch.counterWord entry.1,entry.2))) gathered
  simpa only [ParallelCounter.ordinalResult,Option.map_map,Function.comp_def,
    Nat.sub_zero,ParallelCounter.search_scalar] using narrowed

structure WotsTrace (publicKey secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey)
    (message : Node) (limit : U64) (workers : Nat) (piece : Bool × Aeneas.Std.Array U8 1028#usize) where
  address : Address
  addressCall : encodingAddress publicKey key = .ok address
  search : SearchTrace address message limit workers
  chains : match search.selected with
    | none => piece.1 = false
    | some (counter,digits) => piece.1 = true ∧ ∃ nextAddress,
        lean_sphincs.signing_tasks.wots_chains address secret (stepWord key.leaf) digits
          (CounterSearch.counterWord counter.val)
          (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.repeat 1028#usize 0#u8)) =
            .ok (nextAddress,Aeneas.Std.Array.to_slice piece.2)

theorem wots_trace_spec (publicKey : Aeneas.Std.Array U8 32#usize) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (key : OtsKey) (message : Node) (limit : U64)
    (workers : Nat) (piece : Bool × Aeneas.Std.Array U8 1028#usize)
    (hseed : publicKey.val.take 16 = seed.val)
    (trace : WotsTrace publicKey secret key message limit workers piece) :
    match EthLib.Cryptography.Sphincs.Internal.findCounter EthLib.Cryptography.Sphincs.hashId
      (nativeNode seed) key (nativeNode message) 0 limit.val with
    | none => piece.1 = false
    | some selected => piece.1 = true ∧ FullSign.nativeBytes piece.2.val = FullSign.wotsBytes seed secret key selected := by
  have head := encoding_address_spec publicKey seed key hseed
  rw [trace.addressCall] at head
  simp only [WP.spec_ok] at head
  have hprefix : FullSign.nativeBytes (trace.address.val.take 48) =
      (nativeNode seed).toList ++ (EthLib.Cryptography.Sphincs.adrsEnc key).toList := by
    rw [head]
    exact enc_head_native seed key
  have searched := search_trace_spec trace.address message limit workers trace.search
  have related := search_ethlib (trace.address.val.take 48) message (nativeNode seed) key hprefix limit.val 0
  rw [←searched] at related
  have chains := trace.chains
  cases hs : trace.search.selected with
  | none =>
    rw [hs] at related chains
    cases hc : EthLib.Cryptography.Sphincs.Internal.findCounter EthLib.Cryptography.Sphincs.hashId
        (nativeNode seed) key (nativeNode message) 0 limit.val with
    | none => exact chains
    | some selected => simp only [hc,Option.map_none,searchChoice] at related
  | some entry =>
    rcases entry with ⟨counter,digits⟩
    rw [hs] at related chains
    cases hc : EthLib.Cryptography.Sphincs.Internal.findCounter EthLib.Cryptography.Sphincs.hashId
        (nativeNode seed) key (nativeNode message) 0 limit.val with
    | none => simp only [hc,Option.map_some,searchChoice] at related
    | some selected =>
      rcases selected with ⟨refCounter,code⟩
      simp only [hc,Option.map_some,searchChoice] at related
      obtain ⟨flag,nextAddress,called⟩ := chains
      have proof := ParallelWots.wots_chains_ethlib_spec trace.address seed secret key digits code
        (CounterSearch.counterWord counter.val)
        (Aeneas.Std.Array.to_slice (Aeneas.Std.Array.repeat 1028#usize 0#u8)) 7#u32 0 0 related.2 head (by simp)
      rw [called] at proof
      simp only [WP.spec_ok] at proof
      have hsize : (1028#usize).val = 1028 := by scalar_tac
      refine ⟨flag,?_⟩
      simpa only [Aeneas.Std.Array.to_slice,Slice.from_val,related.1,FullSign.nativeBytes,
        Aeneas.Std.Array.repeat_val,List.map_replicate,List.drop_replicate,hsize,Nat.sub_self,
        List.replicate_zero,List.append_nil] using proof.1

theorem lower_leaf_bound (digest : Aeneas.Std.Array U8 34#usize) (layer : Layer)
    (height : layer.height = 8) : (OtsKey.ofIndex layer (index digest)).leaf < 256 := by
  change (index digest >>> layer.below) % 2^layer.height < 256
  rw [height]
  exact Nat.mod_lt _ (by decide)

theorem cache_path_bytes (cache : lean_sphincs.tree.TopTree) (seed : Node)
    (secret : Aeneas.Std.Array U8 32#usize) (digest : Aeneas.Std.Array U8 34#usize) (path : ParallelXmss.Path)
    (hcache : TopCache.validThrough cache.nodes seed secret 10)
    (called : lean_sphincs.tree.TopTree.path cache
      (stepWord (OtsKey.ofIndex .top (index digest)).leaf) = .ok path) :
    FullSign.nativeBytes (Writer.headBytes path Layer.top.height) =
      FullSign.pathBytes seed secret (OtsKey.ofIndex .top (index digest)) := by
  let key := OtsKey.ofIndex Layer.top (index digest)
  have hl : key.leaf < 1024 := LayerInput.key_leaf_bound .top (index digest)
  have hw : (stepWord key.leaf).val = key.leaf := step_word_value _ (by omega)
  have proof := TopCache.path_ethlib_spec cache (stepWord key.leaf) seed secret (by omega) hcache
  rw [called] at proof
  simp only [WP.spec_ok] at proof
  apply path_bytes_of_values path seed secret key
  have htake : path.val.take key.layer.height = path.val := by
    apply List.take_of_length_le
    have hp : path.val.length = 10 := by simp
    change path.val.length ≤ 10
    omega
  rw [htake]
  have ht : key.tree = 0 := FullSign.key_top_tree (index digest)
    (by simpa only [index] using MessageHashBridge.digest_index_bound digest)
  unfold FullSign.pathValues
  change path.val.map nativeNode = (EthLib.Cryptography.Sphincs.path EthLib.Cryptography.Sphincs.hashId (nativeNode seed)
    (EthLib.Cryptography.Sphincs.prf EthLib.Cryptography.Sphincs.hashId (nativeNode seed) (nativeSeed secret))
    Layer.top key.tree key.leaf).toList
  simpa only [ht,hw] using proof

def routedMessage (forest : Node × Aeneas.Std.Array U8 4224#usize)
    (bottom middle : Node × ParallelXmss.Path) : Layer → Node
  | .bottom => forest.1
  | .middle => bottom.1
  | .top => middle.1

def routedPath (bottom middle : Node × ParallelXmss.Path) (top : ParallelXmss.Path) : Layer → ParallelXmss.Path
  | .bottom => bottom.2
  | .middle => middle.2
  | .top => top

end RustCrypto.ParallelComposition

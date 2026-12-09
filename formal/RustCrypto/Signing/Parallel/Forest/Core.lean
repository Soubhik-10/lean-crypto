module
public import RustCrypto.Signing.Parallel.Forest.Loop
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.ParallelForest
open RustCrypto.WotsChain RustCrypto.AddressBridge RustCrypto.TweakableBridge RustCrypto.WotsEthlib
open ForsSigning (asBytes canonicalSign rows)
set_option maxHeartbeats 500000
set_option maxRecDepth 8192

/-- The actual forest finisher performs canonical ordered root compression and exact opening serialization. -/
@[step] theorem fors_finish_ethlib_spec (publicKey : Aeneas.Std.Array U8 32#usize) (trees : Trees)
    (seed : Node) (secret : Aeneas.Std.Array U8 32#usize) (idx : Nat)
    (digest : Aeneas.Std.Array U8 34#usize)
    (hprefix : publicKey.val.take 16 = seed.val)
    (hcorrect : InputsCorrect trees seed secret idx digest) :
    lean_sphincs.signing_tasks.fors_finish publicKey
      (treeWord (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).tree)
      (stepWord (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).leaf) trees ⦃ out =>
      nativeNode out.1 = (canonicalSign seed secret idx digest).2 ∧
      asBytes out.2.val = (EthLib.Cryptography.Sphincs.encodeFors (canonicalSign seed secret idx digest).1).data.toList ⦄ := by
  unfold lean_sphincs.signing_tasks.fors_finish
  step with ContextFrame.context_frame_spec publicKey seed hprefix as ⟨address,haddress⟩
  have hset := ContextFrame.set_tree_frame_spec address seed .bottom .bottom 0
    (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).tree haddress
  have hbottom : stepWord EthLib.Cryptography.Sphincs.Layer.bottom.toNat = 0#u32 := rfl
  rw [hbottom] at hset
  step with hset as ⟨treeAddress,hscoped⟩
  step with ForsPrimitives.domain_frame_spec treeAddress seed .bottom
    (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).tree 4#u32
    (stepWord (EthLib.Cryptography.Sphincs.OtsKey.ofIndex .bottom idx).leaf) hscoped as ⟨rootsAddress,hhead⟩
  step with accumulator_spec rootsAddress as ⟨roots,hroots⟩
  let initial : Aeneas.Std.Array U8 4224#usize := Aeneas.Std.Array.repeat 4224#usize 0#u8
  step with loop_spec trees roots initial seed secret idx digest hcorrect
    as ⟨nextRoots,nextBytes,hbytes,hrootBytes⟩
  have hrootInput : RustCrypto.bytes nextRoots = EthLib.Cryptography.Sphincs.thInput (nativeNode seed)
      (EthLib.Cryptography.Sphincs.adrsRoots idx)
      (EthLib.Cryptography.Sphincs.packDigests ((rows seed secret idx digest).map Prod.snd)) := by
    apply ByteArray.ext
    apply _root_.Array.toList_inj.1
    rw [source_bytes_list]
    change asBytes nextRoots = _
    rw [hrootBytes,hroots,hhead,ForsSigning.roots_head_native,ForsSigning.roots_full]
    simp only [EthLib.Cryptography.Sphincs.thInput,EthLib.Base.packBytes,ByteArray.data_append,
      Array.toList_append,List.append_assoc]
    rfl
  simp only [alloy_primitives.utils.Keccak256.finalize]
  step with truncate_spec (RustCrypto.digest nextRoots) as ⟨root,hroot⟩
  constructor
  · rw [ForsSigning.canonical_sign]
    apply Vector.toList_inj.1
    rw [native_node_list,hroot,List.map_take,ByteBridge.digest_native]
    rw [EthLib.Cryptography.Sphincs.forsPkFromRoots,th_pure_list,hrootInput]
  · have htail : (asBytes initial.val).drop 4224 = [] := by
      apply List.drop_eq_nil_iff.mpr
      have hsize : (4224#usize).val = 4224 := by scalar_tac
      simpa only [asBytes,List.length_map,hsize] using Nat.le_of_eq initial.property
    rw [htail,List.append_nil] at hbytes
    simpa only [ForsSigning.canonical_sign,ForsSigning.encoded_full] using hbytes

end RustCrypto.ParallelForest

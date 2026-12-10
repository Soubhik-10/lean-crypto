module
public import RustCrypto.Hash.DomainFrame
public import RustCrypto.Hash.Secrets
@[expose] public section
open Aeneas Aeneas.Std Result
namespace RustCrypto.WotsSource
open RustCrypto.WotsChain
open Implementation.Shake256 (Reader)
set_option maxHeartbeats 2000000

def prfAddress (address : Address) (pair : U32) : Address :=
  positioned (domain address 5#u32 pair) 0#u32 0#u32

def chainReader (address : Address) (seed : Aeneas.Std.Array U8 32#usize) (pair : U32) : Reader :=
  Implementation.Shake256.finalize (((prfAddress address pair).val.take 40 ++ seed.val).map
    fun b => UInt8.ofBitVec b.bv)

@[step] theorem chain_secrets_spec (address : Address) (seed : Aeneas.Std.Array U8 32#usize) (pair : U32) :
    lean_sphincs.wots.chain_secrets address seed pair ⦃ r next =>
      r = chainReader address seed pair ∧ next = domain (prfAddress address pair) 0#u32 pair ⦄ := by
  unfold lean_sphincs.wots.chain_secrets
  simp only [lean_sphincs.wots.WOTS_PRF, lean_sphincs.wots.WOTS_CHAIN]
  step with domain_spec
  step with RustCrypto.set_position_spec
  step with RustCrypto.hash_context_secrets_spec
  step with domain_spec
  have ha : address2 = prfAddress address pair := by
    apply Aeneas.Std.Array.ext
    simpa only [prfAddress, positioned, Aeneas.Std.Array.from_val, address1_post] using address2_post
  simp_all [chainReader]

def streamNode (r : Reader) : Node :=
  let bytes := (Implementation.Shake256.read LeanVM.Semantics.keccakF1600 r 18).1
  Aeneas.Std.Array.from (bytes.map fun b => (⟨b.toBitVec⟩ : U8))
    (by simp [bytes, Implementation.Shake256.read_length])

end RustCrypto.WotsSource

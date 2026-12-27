module

public import SharedShake.Contracts
public import SharedShake.DsaRust

@[expose] public section
namespace SharedShake
open LeanCrypto LeanCrypto.Shake
variable (π : State → State)

theorem matrix_order (row col : UInt8) : Rust.matrixSuffix row col = [col, row] := by rfl

/-- Each scalar ML call reads the next rate block. The row and column
arguments have the opposite order in the matrix update. -/
theorem ml_refills (rho : Vector UInt8 32) (row col : UInt8) (seed : Vector UInt8 64)
    (nonce : UInt16) (k : Nat) :
    let refillAt := fun mode input suffix size =>
      let r := start mode π input [suffix]
      (read mode π (afterRefills mode π r size k) size).1
    refillAt Rust.matrixMode rho.toList (Rust.matrixSuffix row col) Rust.matrixBlock =
      (Xof.read (output .shake128 π) ⟨rho.toList ++ [col, row], 168 * k⟩ 168).1 ∧
    refillAt Rust.etaMode seed.toList (Rust.etaSuffix nonce) Rust.etaBlock =
      (Xof.read (output .shake256 π)
        ⟨seed.toList ++ [nonce.toUInt8, (nonce >>> 8).toUInt8], 136 * k⟩ 136).1 := by
  constructor
  · simpa [Rust.matrixMode, matrix_order, Rust.matrixBlock] using
      refill_eq .shake128 π rho.toList [col, row] 168 k
  · simpa [Rust.etaMode, Rust.etaSuffix, Rust.etaBlock] using
      refill_eq .shake256 π seed.toList [nonce.toUInt8, (nonce >>> 8).toUInt8] 136 k

/-- Each scalar SLH node or parent continues a clone of the public-seed state. -/
theorem slh_node {n : Nat} (seed : Vector UInt8 n) (addr : Vector UInt8 32) (value : Bytes) :
    let args := Rust.nodeInputs addr.toList value
    (read Rust.slhMode π (start Rust.slhMode π seed.toList args) n).1 =
      output .shake256 π (seed.toList ++ addr.toList ++ value) n := by
  simpa [Rust.slhMode, Rust.nodeInputs] using
    (stream .shake256 π seed.toList [addr.toList, value] n 0).1

theorem slh_parent {n : Nat} (seed : Vector UInt8 n) (addr : Vector UInt8 32)
    (left right : Bytes) :
    let args := Rust.parentInputs addr.toList left right
    (read Rust.slhMode π (start Rust.slhMode π seed.toList args) n).1 =
      output .shake256 π (seed.toList ++ addr.toList ++ left ++ right) n := by
  simpa [Rust.slhMode, Rust.parentInputs] using
    (stream .shake256 π seed.toList [addr.toList, left, right] n 0).1

namespace Consumers

/-- A fresh output buffer, filled by the reader after the listed updates. -/
def digest (first : Bytes) (parts : List Bytes) (n : Nat) :=
  (read .shake256 π (start .shake256 π first parts) n).1

theorem digest_eq (first : Bytes) (parts : List Bytes) (n : Nat) :
    digest π first parts n = output .shake256 π (first ++ parts.flatten) n :=
  (stream .shake256 π first parts n 0).1

/-- K, L, mask bytes, packed bytes per row and challenge bytes. -/
def sizes (large : Bool) :=
  let (k,l,p,g,c) := Rust.mlProfile large
  (k,l,32 * (p+1),256 * (((8380417-1)/(2*g)-1).log2 + 1) / 8,c)

theorem profiles :
    sizes false = (4,4,576,192,32) ∧ sizes true = (6,5,640,128,48) := by decide

theorem ml_seed (large : Bool) (seed : Vector UInt8 32) (pk : Bytes) :
    let (k,l,_,_,_) := sizes large
    let full := digest π seed.toList [[k.toUInt8, l.toUInt8]] 128
    let rho := full.take 32
    let rest := full.drop 32
    let expanded := output .shake256 π (seed.toList ++ [k.toUInt8, l.toUInt8]) 128
    rho = expanded.take 32 ∧ rest.take 64 = (expanded.drop 32).take 64 ∧
    rest.drop 64 = expanded.drop 96 ∧ digest π pk [] 64 = output .shake256 π pk 64 := by
  simp [digest_eq]

theorem ml_message (tr : Vector UInt8 64) (ctx msg : Bytes) (h : ctx.length < 256)
    (key random : Vector UInt8 32) :
    let mu := digest π [] (Rust.muArgs tr.toList ctx msg) 64
    let expected := output .shake256 π (tr.toList ++ [0,ctx.length.toUInt8] ++ ctx ++ msg) 64
    ctx.length.toUInt8.toNat = ctx.length ∧ mu = expected ∧
      digest π [] (Rust.maskArgs key.toList random.toList mu) 64 =
        output .shake256 π (key.toList ++ random.toList ++ expected) 64 := by
  simp [digest_eq, Rust.muArgs, Rust.maskArgs, Nat.mod_eq_of_lt h]

theorem ml_mask (large : Bool) (seed : Vector UInt8 64) (nonce : UInt16) :
    let width := (sizes large).2.2.1
    digest π seed.toList [Rust.etaSuffix nonce] width = output .shake256 π
      (seed.toList ++ [nonce.toUInt8, (nonce >>> 8).toUInt8]) (if large then 640 else 576) := by
  cases large <;> simp [digest_eq, profiles.1, profiles.2, Rust.etaSuffix]

/-- Both the candidate and the reconstructed rows enter the challenge
    hash in increasing order. The packed rows are inputs to this theorem. -/
theorem ml_rows (large : Bool) (mu : Vector UInt8 64)
    (rows : Vector (Vector UInt8 (sizes large).2.2.2.1) (sizes large).1) :
    let data := rows.toList.map Vector.toList
    digest π mu.toList data (sizes large).2.2.2.2 =
      output .shake256 π (mu.toList ++ data.flatten) (if large then 48 else 32) := by
  dsimp only
  rw [digest_eq]
  cases large <;> rfl

theorem ml_challenge (seed : Bytes) (k : Nat) :
    let r := start .shake256 π [] [seed]
    let signs := read .shake256 π r 8
    signs.1 = output .shake256 π seed 8 ∧
      (read .shake256 π (afterRefills .shake256 π signs.2 1 k) 1).1 =
        (Xof.read (output .shake256 π) ⟨seed, 8+k⟩ 1).1 := by
  exact ⟨by simpa using (stream .shake256 π [] [seed] 8 0).1,
    by simpa using read_offset .shake256 π [] seed 8 1 k⟩

def slhSizes := Rust.slhProfiles.map fun (n,d,h,t,b) =>
  (n, (t*b+7)/8 + ((d-1)*h+7)/8 + (h+7)/8)

theorem slh_profiles : slhSizes = [(16,30),(32,47),(32,49)] ∧
    Rust.slhDomains = (1,4) := by decide

def pureMessage (first second msg ctx : Bytes) (n : Nat) :=
  digest π first [second, [0, ctx.length.toUInt8], ctx, msg] n

theorem slh_message {n : Nat} (prf random : Vector UInt8 n) (pk : Vector UInt8 (2*n))
    (msg ctx : Bytes) (h : ctx.length ≤ 255) (size : Nat) :
    let framed := [0, ctx.length.toUInt8] ++ ctx ++ msg
    let r := pureMessage π prf.toList random.toList msg ctx n
    ctx.length.toUInt8.toNat = ctx.length ∧
    r = output .shake256 π (prf.toList ++ random.toList ++ framed) n ∧
    pureMessage π r pk.toList msg ctx size =
      output .shake256 π (r ++ pk.toList ++ framed) size := by
  simp [pureMessage, digest_eq, Nat.mod_eq_of_lt (show ctx.length < 256 by omega)]

/-- Groups are the completed WOTS+ chains or FORS roots in lane order.
    The public seed is cloned before the domain and key pair are added. -/
def compress {n : Nat} (seed : Vector UInt8 n) (tree : Vector UInt8 16)
    (kind key : UInt32) (groups : List (List Bytes)) (tail : List Bytes) :=
  let address := tree.toList ++ be32 kind ++ be32 key ++ List.replicate 8 0
  digest π seed.toList (address :: (groups.map List.flatten ++ tail)) n

theorem slh_compress {n : Nat} (seed : Vector UInt8 n) (tree : Vector UInt8 16)
    (key : UInt32) (groups : List (List Bytes)) (tail : List Bytes) :
    let expected := fun kind => output .shake256 π
      (seed.toList ++ tree.toList ++ be32 kind ++ be32 key ++ List.replicate 8 0 ++
       (groups.flatten ++ tail).flatten) n
    compress π seed tree Rust.slhDomains.1 key groups tail = expected 1 ∧
    compress π seed tree Rust.slhDomains.2 key groups tail = expected 4 := by
  have order : (groups.map List.flatten).flatten = groups.flatten.flatten := by
    induction groups <;> simp_all
  simp [compress, digest_eq, order, slh_profiles.2]

end Consumers
end SharedShake

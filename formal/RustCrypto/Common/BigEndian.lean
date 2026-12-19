module
public import Statement.LeanSphincs
public import LeanCrypto.BigEndian
@[expose] public section
namespace RustCrypto.BigEndian

theorem fold_bytes (bytes : Sphincs.Bytes) (acc : Nat) :
    bytes.foldl (fun a (b : UInt8) => 256 * a + b.toNat) acc =
      256 ^ bytes.length * acc + Sphincs.toNat bytes :=
  LeanCrypto.BigEndian.fold_bytes bytes acc

theorem toNat_lt (xs : Sphincs.Bytes) : Sphincs.toNat xs < 256^xs.length :=
  LeanCrypto.BigEndian.toNat_lt xs

theorem bigEndian_succ (n x : Nat) :
    Sphincs.bigEndian (n+1) x = Sphincs.bigEndian n (x / 256) ++ [x.toUInt8] :=
  LeanCrypto.BigEndian.bigEndian_succ n x

theorem bigEndian_toNat (xs : Sphincs.Bytes) : Sphincs.bigEndian xs.length (Sphincs.toNat xs) = xs :=
  LeanCrypto.BigEndian.bigEndian_toNat xs

theorem toNat_bigEndian (n x : Nat) (hx : x < 256^n) : Sphincs.toNat (Sphincs.bigEndian n x) = x :=
  LeanCrypto.BigEndian.toNat_bigEndian n x hx

end RustCrypto.BigEndian

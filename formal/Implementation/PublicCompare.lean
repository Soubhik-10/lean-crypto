import Implementation.ReferenceCli

def main (args : List String) : IO UInt32 := do
  let [directory] := args.filter (· != "--sphincs") | do
    IO.eprintln "usage: native-kat CORPUS_DIR [--sphincs]"
    return 2
  SignatureKat.compareDirectory
    (System.FilePath.mk directory / "lean_sphincs/tests/lean_sphincs/ethlib")
    ["key_gen", "sign", "verify"] SignatureKat.runPublic

import Radolean.CNFDef
def main (args : List String) : IO Unit := do
  let a := args[0]!.toNat!; let b := args[1]!.toNat!
  IO.FS.writeFile args[2]! (Std.Sat.CNF.dimacs (Rado.rcnf a b))

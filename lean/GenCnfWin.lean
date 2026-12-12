import Radolean.WinDef
def main (args : List String) : IO Unit := do
  let D := args[0]!.toNat!; let T := args[1]!.toNat!; let m := args[2]!.toNat!
  IO.FS.writeFile args[3]! (Std.Sat.CNF.dimacs (Rado.Win.wcnf D T m))

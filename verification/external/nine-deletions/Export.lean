import SquarePacking.Finite.NineDeletions

open SquarePacking.Finite.NineDeletions

def main : IO Unit := do
  for k in [17:27] do
    let b := budget k
    IO.println s!"{k} {b.line} {b.points} {b.need}"

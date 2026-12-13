import SquarePacking.CubePacking.SquareSections.Weights

def main : IO Unit := do
  for r in SquarePacking.CubePacking.SquareSections.rows do
    IO.println s!"{r.hundredths} {r.area} {r.bonus}"

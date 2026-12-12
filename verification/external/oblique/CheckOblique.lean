import SquarePacking.CubePacking.SideThree.Patch.Oblique.Check

/-! Evaluate the exact Boolean in the external certificate hypothesis. -/

open SquarePacking.CubePacking.Seventeen.Patch.Oblique

def main : IO Unit := do
  unless check do
    throw <| IO.userError "Oblique patch check failed"
  IO.println "Oblique patch verified all five sign pairs and their bisection trees."

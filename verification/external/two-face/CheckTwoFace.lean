import SquarePacking.CubePacking.Dichotomy.Grid

/-! Evaluate the Boolean in Dichotomy.Covered, using the same definition as the proof. -/

open SquarePacking.CubePacking.Dichotomy

def main : IO Unit := do
  unless check do
    throw <| IO.userError "Two-face orientation cover failed"
  IO.println "Two-face orientation cover passed"

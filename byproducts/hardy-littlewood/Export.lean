import SquarePacking.HardyLittlewood

open SquarePacking.HardyLittlewood

/-- Parameters of the Lean implication, in the same units as the integer programs. -/
def main : IO Unit := do
  let p := twoColumn []
  IO.println s!"period {p.w} {p.h}"
  for a in p.atoms do
    IO.println s!"atom {a.x} {a.y} {a.weight}"
  IO.println s!"threshold {p.k} {p.d}"
  IO.println s!"cost {periodPrice}"

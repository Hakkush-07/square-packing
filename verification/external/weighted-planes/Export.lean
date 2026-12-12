import SquarePacking.CubePacking.GridCover

/- Export every nonzero plane, including the reflected weights at the middle,
   and the exact rational root box used by minimumSide_eq_of_cover. -/

open SquarePacking.CubePacking.GridPlanes

private def scaled (x : ℚ) : IO Int := do
  let y := x * 100000000
  if y.den != 1 then
    throw (IO.userError s!"endpoint {x} is off the fixed-point grid")
  return y.num

def main : IO Unit := do
  for k in [4:9] do
    let box := initialBox k
    let bounds ← [box.bLo, box.bHi, box.cLo, box.cHi, box.hLo, box.hHi].mapM scaled
    let planes := (List.range (100 * k + 1)).filter (fun p => weight k p != 0)
    IO.println s!"{k} {firstCount k} {String.intercalate " " (bounds.map toString)} {planes.length}"
    for p in planes do
      IO.println s!"{p} {weight k p}"

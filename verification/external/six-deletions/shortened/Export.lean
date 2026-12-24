import SquarePacking.Finite.SixDeletions.Shortened

/- Decode both files independently of the Python reader. Export mesh,
line entries, charges and all eight images for comparison on stdin. -/

open SquarePacking.Finite.SixDeletions Shortened

private def base := System.FilePath.mk "verification/external/six-deletions/shortened/data"

private def emit (row : List ℕ) : IO Unit :=
  IO.println (String.intercalate " " (row.map toString))

private def readRow (s : String) : IO (List ℕ) := do
  let some row := (s.splitOn " ").mapM String.toNat?
    | throw (IO.userError "invalid row of natural numbers")
  return row

private def check (b : Board) : IO Unit := do
  let dir := base / toString b.count
  let m := b.grid * b.resolution
  unless b.units % b.resolution == 0 && b.edge % 20 == 0 && b.cut % 2 == 0 do
    throw (IO.userError "nonintegral mesh or selector shift")
  let mesh := (Array.range (m+1)).map fun i =>
    let offset := if i < m/2 then 0 else if i == m/2 then b.cut/2 else b.cut
    i*b.units/b.resolution - offset
  unless mesh[0]! == 0 && mesh.back! == b.edge do
    throw (IO.userError "wrong board side")
  let lines ← IO.FS.lines (dir / "lines.txt")
  unless lines.size == m+1 do throw (IO.userError "line count")
  let mut horizontal := 0
  let mut entries := #[]
  for line in lines do
    let row ← readRow line
    unless row.length == m do throw (IO.userError "line length")
    entries := entries.push row
    for w in row, j in [:m] do
      unless mesh[j]! < mesh[j+1]! do throw (IO.userError "unordered mesh")
      let raw := w * b.resolution * (mesh[j+1]! - mesh[j]!)
      horizontal := horizontal + raw / b.units + if raw % b.units == 0 then 0 else 1
  let tags ← IO.FS.lines (dir / "selectors.txt")
  unless tags.size == b.seeds + 1 && tags[0]! == toString b.seeds do
    throw (IO.userError "selector count")
  let points ← IO.FS.lines (dir / "points.txt")
  unless points.size == 1 && (← readRow points[0]!) == [0, b.threshold] do
    throw (IO.userError "threshold")
  let total := b.lines + b.selectors
  unless 2 * horizontal == b.lines && b.threshold == total / b.count + 1 do
    throw (IO.userError "line cost or threshold mismatch")
  emit [b.count, b.grid, b.resolution, b.units, b.cut, b.seeds, b.lines, b.selectors,
    b.threshold, b.count * b.threshold - total]
  emit mesh.toList
  for row in entries do emit row
  let mut fees := 0
  for row in tags[1:] do
    let w :: knots := row.splitOn " " | throw (IO.userError "missing selector")
    let some weight := w.toNat? | throw (IO.userError "invalid weight")
    let some values := knots.mapM String.toInt? | throw (IO.userError "invalid projection")
    unless values.length == 12 do throw (IO.userError "selector width")
    let seed : Replay.Tag := ⟨weight, fun i => values[i.val]!, b.units⟩
    for swap in [false, true] do
      for x in [false, true] do
        for y in [false, true] do
          let tag := seed.image b.edge swap x y
          fees := fees + tag.weight
          let samples := List.ofFn fun i => toString (tag.sample i)
          IO.println (String.intercalate " " (toString tag.weight :: samples))
  unless fees == b.selectors do throw (IO.userError "wrong selector cost")

def main : IO Unit := do
  check seven
  check eight

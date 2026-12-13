import SquarePacking.Finite.FineGrid
import SquarePacking.Finite.FineGrid.Periods
import SquarePacking.Finite.Clamping

/- Replay the two- and three-period envelope computations on the cells used by
the Lean measure. Also check the mass on square and rectangular boards. -/

open SquarePacking.Finite FineGrid

private def savingUnits : Nat := 4 * 3680214120139

example (a b : ℝ) : fineProfile.budget a b = a * b - savingUnits / (16 ^ 2 * (scale : ℝ)) := by
  rw [budget_fine]
  norm_num [savingUnits, scale]

example : windowUnits / (16 * (scale : ℝ)) = envelopeBound := by
  norm_num [windowUnits, scale, envelopeBound]

example : supplementWeight / (scale : ℝ) = fineProfile.bonus := by
  norm_num [supplementWeight, scale, fineProfile]

private def checkMass (width height : Nat) : IO Unit := do
  let mut total := 0
  for i in [:width] do
    for j in [:height] do
      total := total + cellWeight i (width - 1 - i) j (height - 1 - j)
  unless total + savingUnits == width * height * scale do
    throw <| IO.userError s!"wrong mass on the {width} by {height} mesh"

private def checkWallPhases : IO Unit := do
  -- The third period on a side-20.5 board is clear of all corner supplements.
  let last := 16 * 20 + 8 - 1
  for d in List.finRange 116 do
    for phase in List.finRange 16 do
      let t := 116 + 2 * 16 + phase.val
      let far := last - d.val
      let opposite := last - t
      let expected := wallWeight d phase
      for weight in [cellWeight d far t opposite, cellWeight far d t opposite,
          cellWeight t opposite d far, cellWeight t opposite far d] do
        unless weight == expected do
          throw <| IO.userError s!"wrong wall cell at depth {d}, phase {phase}"

private def checkEnvelope (size : Nat) : IO Unit := do
  let mut weights := #[]
  for t in [:size] do
    let x := xWallWeight t (size - 1 - t)
    let y := yWallWeight t (size - 1 - t)
    unless x == y do throw <| IO.userError s!"wall envelopes differ at cell {t}"
    weights := weights.push x
  let mut largest := 0
  for i in [:size - 22] do
    largest := max largest ((weights.extract i (i + 23)).foldl (· + ·) 0)
  unless largest == windowUnits do
    throw <| IO.userError s!"largest 23-cell sum on {size} cells was {largest}"

def main : IO Unit := do
  let parsed ← IO.ofExcept Table.readTables
  unless Table.weights == parsed do throw <| IO.userError "Lean table differs from field16.txt"
  checkWallPhases
  -- A board of side 16.5 has an open region covered by all four supplements.
  unless cellWeight 131 132 131 132 == scale + 4 * supplementWeight do
    throw <| IO.userError "wrong weight at the four-corner overlap"
  for width in [264, 280] do
    checkEnvelope width
    for height in [264, 280] do
      checkMass width height
  IO.println "PASS fine-grid masses, wall phases, corner overlap and both wall envelopes"

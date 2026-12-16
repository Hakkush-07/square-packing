import SquarePacking.Finite.SixDeletions

/- Compare the actual rectangle constants and finite costs with all.py --inputs. -/
open SquarePacking.Finite.SixDeletions

private def base := System.FilePath.mk "verification/external/six-deletions"
private def data := base / "upstream" / "analytical" / "eighteen"

private def parseNumbers (s : String) : IO (List ℕ) := do
  let words := (s.splitToList (fun ch => ch == ',' || ch.isWhitespace)).filter (!·.isEmpty)
  let some ns := words.mapM String.toNat? | throw (IO.userError "expected natural numbers")
  return ns

/-- Decode the 72 lists as data. Unlike the Python difference array, add
the original mass directly to every tenth of each distinct reflection. -/
private def decode : IO (Array ℕ) := do
  let text ← IO.FS.readFile (data / "FundedData.lean")
  let blocks := (text.splitOn "def chunk").drop 1
  unless blocks.length == 72 do throw (IO.userError "wrong number of chunks")
  let mut weights := Array.replicate (141 * 140) 0
  let mut count := 0
  for block in blocks do
    let body := ((block.splitOn "[").getD 1 "" |>.splitOn "]").headD ""
    for code in ← parseNumbers body do
      let p := code % 141
      let j := code / 141 % 141
      let len := code / 141 ^ 2 % 141
      let w := code / 141 ^ 3
      unless len > 0 && j + len ≤ 140 && w > 0 do throw (IO.userError "invalid line segment")
      for r in [p, 140 - p].eraseDups do
        for start in [j, 140 - j - len].eraseDups do
          for col in [start:start + len] do
            weights := weights.modify (140 * r + col) (· + w)
      count := count + 1
  unless count == 4549 do throw (IO.userError "wrong number of seeds")
  return weights

private def checkLines : IO Unit := do
  let weights ← decode
  let A := fun p j => weights[140 * p + j]!
  unless arraySum A fixedRows fixedCols == fixedMass && arraySum A fixedRows period == widthStep &&
      arraySum A period fixedCols == heightStep && arraySum A period period == 0 do
    throw (IO.userError "line sums disagree with the Lean input")
  let C := (← parseNumbers (← IO.FS.readFile (data / "refit.txt"))).toArray
  unless C.size == 68 * 68 do throw (IO.userError "wrong corner size")
  let mut before := 0
  let mut after := 0
  for p in [:68] do
    for j in [:68] do
      let original := A (if p ≤ 60 then p else 70 + p % 10) (if j < 60 then j else 70 + j % 10)
      let revised := C[68 * p + j]!
      if (60 ≤ p || 60 ≤ j) && revised < original then
        throw (IO.userError s!"decrease outside the corner at {p}, {j}")
      before := before + original
      after := after + revised
  unless before == after + refitSaving do throw (IO.userError "incorrect corner saving")
  for i in [:6] do
    let start := i * 10
    let h := arraySum A (List.range' (start + 1) 10) period
    let v := arraySum A period (List.range' start 10)
    let area := (start + 10 - 58) * (scale / 10)
    unless h + v + area == scale + reductions[i]! && reductions[i]! ≤ A 70 (start + 5) do
      throw (IO.userError s!"incorrect reduction in band {i}")
  unless (period.map (A 58)).all (fun z => capDensity ≤ 10 * z) do
    throw (IO.userError "insufficient density on the cap line")

/-- The line file stores one orientation. Each selector seed has eight images,
including multiplicities. This checks costs only, leaving geometry to the replays. -/
private def checkNine : IO Unit := do
  let lines ← IO.FS.lines (base / "nine" / "lines.txt")
  unless lines.size == 181 do throw (IO.userError "wrong side-nine line count")
  let mut horizontal := 0
  for line in lines do
    let masses ← parseNumbers line
    unless masses.length == 180 do throw (IO.userError "wrong side-nine row width")
    horizontal := horizontal + masses.sum
  let selectors ← IO.FS.lines (base / "nine" / "selectors.txt")
  unless selectors.size == 6514 && selectors[0]! == "6513" do
    throw (IO.userError "wrong number of selector seeds")
  let mut seeds := 0
  for row in selectors[1:] do
    let w :: knots := row.splitOn " " | throw (IO.userError "missing weight")
    let some weight := w.toNat? | throw (IO.userError "invalid selector weight")
    unless knots.length == 12 && knots.all (·.toInt?.isSome) do
      throw (IO.userError "invalid selector knots")
    seeds := seeds + weight
  unless 2 * horizontal == nine.measureCost && 8 * seeds == nine.selectorCost do
    throw (IO.userError "side-nine charges disagree with the Lean input")

def main : IO Unit := do
  checkLines
  checkNine
  IO.println s!"scale {scale}"
  IO.println s!"horizontal {reference} {widthStep} {heightStep}"
  IO.println s!"fixed {fixedMass} {refitSaving}"
  IO.println ("reductions " ++ String.intercalate " " (reductions.map toString))
  IO.println s!"corner {cornerTarget} {supplement}"
  IO.println s!"cap {capDensity}"
  for r in probes do
    let costs := [r.side, r.depthTenths, r.prescribed] ++ r.arm ++ [r.middle, r.lower]
    IO.println ("probes " ++ String.intercalate " " (costs.map toString))
  for r in rows do
    IO.println s!"finite {r.side} {r.threshold} {r.measureCost} {r.selectorCost}"
    if r.side == nine.side then
      let c := nineCross
      IO.println s!"crosscheck {c.side} {c.threshold} {c.measureCost} {c.selectorCost}"

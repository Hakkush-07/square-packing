import SquarePacking.Finite.SixDeletions

/- Compare the budgets with all.py --inputs and the actual segments with --check-layout. -/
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

private def decodeLayout (A C : Layout.Grid) : IO Layout.Data := do
  let loss := fun j : ℕ => if j < 60 && j % 10 == 5 then reductions[j / 10]! else 0
  let walls : Layout.Data := {
    remainder := fun _ _ => 0
    horizontal := fun p i => A p (70 + i)
    vertical := fun j i => A (70 + i) j - (if i = 0 then loss j else 0)
    loss := loss }
  -- In the 68 by 68 block the only integer grid line beyond 6 would be 7.
  -- Thus neither strip contains a correction inside this block.
  for p in [:68] do
    for j in [:68] do
      unless walls.corner p j ≤ C p j do
        throw (IO.userError s!"negative remainder at {p}, {j}")
  let D := { walls with remainder := fun p j => C p j - walls.corner p j }
  unless D.check do throw (IO.userError "corrected layout failed its finite tests")
  return D

private def checkLines : IO Layout.Data := do
  let weights ← decode
  let A := fun p j => weights[140 * p + j]!
  unless Layout.totalsCheck A do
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
  decodeLayout A (fun p j => C[68 * p + j]!)

private def emitGrid (P J : ℕ) (A : Layout.Grid) : IO Unit := do
  for p in [:P] do
    IO.println (String.intercalate " " ((List.range J).map fun j => toString (A p j)))

/-- Number the 24 signed rays counterclockwise, starting at (20,-20).
Reflections reverse this order. This decoder uses indices, independently
of the Python expansion by lookup of signed normal vectors. -/
private def image (seed : Replay.Tag) (swap x y : Bool) : Replay.Tag :=
  { seed with sample := fun i =>
    let z := (#[-20, -7, -2, 0, 2, 7] : Array ℤ)[i.val % 6]!
    let (p, q) := if i.val < 6 then (20, z) else (-z, 20)
    let shift := ((if x then p else 0) + (if y then q else 0)) * 450000000
    let j := if x then (42 - i.val) % 24 else i.val
    let j := if y then (30 - j) % 24 else j
    let j := if swap then (36 - j) % 24 else j
    let v := seed.sample ⟨j % 12, Nat.mod_lt _ (by decide)⟩
    (if j < 12 then v else -v) + shift }

private def checkNine (emit : Bool := false) : IO Unit := do
  let lines ← IO.FS.lines (base / "nine" / "lines.txt")
  unless lines.size == 181 do throw (IO.userError "wrong side-nine line count")
  let mut horizontal := 0
  for line in lines do
    let masses ← parseNumbers line
    unless masses.length == 180 do throw (IO.userError "wrong side-nine row width")
    horizontal := horizontal + masses.sum
    if emit then IO.println (String.intercalate " " (masses.map toString))
  let selectors ← IO.FS.lines (base / "nine" / "selectors.txt")
  unless selectors.size == 6514 && selectors[0]! == "6513" do
    throw (IO.userError "wrong number of selector seeds")
  let mut seeds := 0
  for row in selectors[1:] do
    let w :: knots := row.splitOn " " | throw (IO.userError "missing weight")
    let some weight := w.toNat? | throw (IO.userError "invalid selector weight")
    let some values := knots.mapM String.toInt? | throw (IO.userError "invalid selector knots")
    unless values.length == 12 do throw (IO.userError "wrong selector width")
    if emit then
      let seed : Replay.Tag := ⟨weight, fun i => values[i.val]!⟩
      for swap in [false, true] do
        for x in [false, true] do
          for y in [false, true] do
            let tag := image seed swap x y
            let entries := List.ofFn fun i => toString (tag.sample i)
            IO.println (String.intercalate " " (toString tag.weight :: entries))
    seeds := seeds + weight
  unless 2 * horizontal == nine.measureCost && 8 * seeds == nine.selectorCost do
    throw (IO.userError "side-nine charges disagree with the Lean input")

def main (args : List String) : IO Unit := do
  let D ← checkLines
  if args == ["--layout"] then
    emitGrid 141 140 (D.board 14 14)
    emitGrid 76 76 D.corner
    emitGrid 59 90 D.along
    emitGrid 91 58 D.across
    for r in probes do
      emitGrid (10 * r.side + 1) (10 * r.side) (r.frozen D.corner)
    checkNine true
    return
  unless args.isEmpty do throw (IO.userError "expected no arguments or --layout")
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

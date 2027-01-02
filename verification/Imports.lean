import Lean.Elab.ParseImportsFast

/-! Check the project import graph directly from source, before any project build. -/

open Lean

abbrev Imports := Std.HashMap Name (Array Name)

def readImports : IO Imports := do
  let root : System.FilePath := "SquarePacking"
  let files := (← root.walkDir).push (root.withExtension "lean")
  let mut graph : Imports := {}
  for file in files do
    if file.extension != some "lean" then continue
    let mod := (String.intercalate "." (file.withExtension "").components).toName
    let header ← parseImports' (← IO.FS.readFile file) file.toString
    let deps := header.imports.map (·.module) |>.filter (Name.isPrefixOf `SquarePacking)
    graph := graph.insert mod deps
  return graph

def reachable (graph : Imports) (root : Name) : IO (Std.HashSet Name) := do
  let mut seen := ({} : Std.HashSet Name)
  let mut todo := [root]
  repeat
    let mod :: rest := todo | break
    todo := rest
    if seen.contains mod then continue
    let some deps := graph[mod]?
      | throw <| IO.userError s!"No source for {mod} while checking {root}"
    seen := seen.insert mod
    todo := deps.toList ++ todo
  return seen

def main : IO Unit := do
  let graph ← readImports
  let all ← reachable graph `SquarePacking
  for mod in graph.keys do
    unless all.contains mod do
      throw <| IO.userError s!"{mod} is unreachable from SquarePacking.lean"
  -- The earlier order bounds and the four-orientation construction can be
  -- checked before the sharp lower bound and its consequences. Include
  -- submodules, since importing a single lemma also creates a dependency.
  let sharp := [`SquarePacking.WastedSpace.SharpWaste, `SquarePacking.WastedSpace.Transition,
    `SquarePacking.WastedSpace.Row, `SquarePacking.WastedSpace.BelowInteger]
  for entry in [`HalfInteger, `RealSides, `GridThreshold, `Orientations,
      `OrientationThreshold, `AboveGridWaste, `FourAngles] do
    let deps ← reachable graph (`SquarePacking.WastedSpace ++ entry)
    for dep in deps do
      -- BelowInteger.lean itself is the earlier half-unit estimate.
      if dep != `SquarePacking.WastedSpace.BelowInteger && sharp.any (·.isPrefixOf dep) then
        throw <| IO.userError s!"WastedSpace.{entry} unexpectedly depends on {dep}"
  -- The order results stand alone. The optimized construction uses
  -- neither the covering lower estimates nor a packing waste theorem.
  for entry in [`SquareCovering.Profile.Order, `SquareCovering.Order,
      `SquareCovering.Comparison, `SquareCovering.Inverse.Deletions] do
    let deps ← reachable graph (`SquarePacking ++ entry)
    for dep in deps do
      if (`SquarePacking.SquareCovering.Sharp).isPrefixOf dep then
        throw <| IO.userError s!"{entry} unexpectedly depends on {dep}"
  let upper ← reachable graph `SquarePacking.SquareCovering.Sharp.Upper
  for dep in upper do
    if [`SquarePacking.SquareCovering.Lower, `SquarePacking.SquareCovering.Rigidity,
        `SquarePacking.SquareCovering.Profile.Gap, `SquarePacking.SquareCovering.Comparison,
        `SquarePacking.WastedSpace].any (·.isPrefixOf dep) then
      throw <| IO.userError s!"SquareCovering.Sharp.Upper unexpectedly depends on {dep}"
  -- A certificate uses arithmetic alone. The two finite transfer proofs are
  -- independent of each other and of the planar asymptotic lower bound.
  let geometry := [`CubePacking.Basic, `HypercubePacking.Basic]
  let extraSideThree := [`CubePacking.SideThree.Patch.Triangle.Certificate,
    `CubePacking.SideThree.Patch.Oblique.Check, `CubePacking.SideThree.Transverse.Certificate,
    `CubePacking.Seventeen.FaceTest.Certificate, `CubePacking.Seventeen.EdgeSegments.Certificate]
  let orientation := `CubePacking.SideThree.Orientation.Certificate
  let checks := orientation :: extraSideThree
  let constraints := [
      -- The side bounds take the waste inequality as input. The obstruction
      -- takes the two test estimates as inputs and can be checked without their proofs.
      (`WastedSpace.GridThreshold.SideBounds, [`WastedSpace.GridThreshold.Cells,
        `WastedSpace.GridThreshold.PhaseCount, `WastedSpace.GridThreshold.StrictSign]),
      (`WastedSpace.GridThreshold.Obstruction, [`WastedSpace.GridThreshold.StrictSign,
        `WastedSpace.GridThreshold.CutoffFourier, `WastedSpace.GridThreshold.SmoothedDerivatives]),
      -- SharpLimit reaches the wall argument and its local estimates. They may
      -- reuse the scalar budget lemma, but require none of the earlier
      -- path, middle-angle or signed-block arguments.
      (`Deficiency.SharpLimit, [`Deficiency.Coefficients.Paths, `Deficiency.Coefficients.Charging,
        `Deficiency.Coefficients.Middle, `Deficiency.Coefficients.Blocks]),
      -- Padding uses only packing geometry. The order bounds work independently
      -- of the sharp coefficient and the translation to Daniel's predicate.
      (`Deficiency.Rectangle.Padding, [`Deficiency.Asymptotics, `WastedSpace.TwoSided,
        `Geometry.Sqpack]),
      (`Deficiency.Rectangle, [`Deficiency.SharpLimit, `Deficiency.WallSequence,
        `Deficiency.Rectangle.Band, `Geometry.Sqpack]),
      -- The band argument uses packing and padding independently of the
      -- lower bounds. The scale optimization is pure real arithmetic.
      (`Deficiency.Rectangle.Upper, [`Deficiency.Rectangle, `Deficiency.SharpLimit,
        `Deficiency.WallSequence, `Deficiency.Asymptotics, `WastedSpace.TwoSided]),
      (`Deficiency.Rectangle.Optimization, [`Deficiency.Rectangle.Band, `Geometry.Basic]),
      -- Choosing the horizontal witness uses the common board construction,
      -- independently of both the band input and the four-wall conclusion.
      (`Deficiency.Rectangle.Boards, [`Deficiency.Rectangle.Band, `Deficiency.WallSequence,
        `Deficiency.SharpLimit]),
      (`Deficiency.WallSequence, [`Deficiency.Rectangle.Band, `Deficiency.Rectangle.Boards]),
      -- The two-wall argument is independent of the shape of the board.
      -- Only the ratio to ordinary square compression imports the square limit.
      (`Deficiency.Rectangle.TwoWalls, [`Deficiency.WallSequence.Board,
        `Deficiency.Rectangle.Band, `Deficiency.Rectangle.Boards]),
      (`Deficiency.Rectangle.Lower, [`Deficiency.Rectangle.Upper, `Deficiency.Rectangle.Band,
        `Deficiency.Rectangle.Optimization, `Deficiency.SharpLimit, `Deficiency.WallSequence]),
      (`Deficiency.Rectangle.Diagonal, [`Deficiency.SharpLimit, `Deficiency.WallSequence]),
      -- Local estimates on wide rectangles use only the field and packing
      -- estimates, independently of either limiting deficiency theorem.
      (`Deficiency.Rectangle.Estimates, [`Deficiency.Rectangle.Band, `Deficiency.Rectangle.Lower,
        `Deficiency.WallSequence.Board, `Deficiency.WallSequence, `Deficiency.SharpLimit]),
      -- Strips and columns precede the cut, passage and wall arguments.
      (`Deficiency.Rectangle.UniformBlocks, [`Deficiency.Rectangle.Band, `Deficiency.Rectangle.Lower,
        `Deficiency.OrderedCover, `Deficiency.WallSequence, `Deficiency.SharpLimit]),
      -- The full-width cut is chosen before the wall tests. The uniform
      -- lower bounds use neither the single band nor the square limit.
      (`Deficiency.Rectangle.Passages, [`Deficiency.WallSequence.Board, `Deficiency.Rectangle.Band,
        `Deficiency.Rectangle.Lower, `Deficiency.WallSequence, `Deficiency.SharpLimit]),
      (`Deficiency.Rectangle.Directional, [`Deficiency.Rectangle.Upper, `Deficiency.Rectangle.Band,
        `Deficiency.Rectangle.Optimization, `Deficiency.SharpLimit, `Deficiency.WallSequence]),
      (`Deficiency.Rectangle.Uniform, [`Deficiency.SharpLimit, `Deficiency.WallSequence]),
      -- The explicit cover only needs the elementary covering problem.
      (`SquareCovering.Construction.UpperBound, [`SquareCovering.Attainment,
        `SquareCovering.Enlargement, `SquareCovering.Lower.Transfer, `WastedSpace]),
      -- The covering lower bounds apply to every cover, independently of the construction.
      (`SquareCovering.Lower.Transfer, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Attainment, `SquareCovering.Enlargement]),
      (`SquareCovering.Rigidity.Away, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Attainment, `SquareCovering.Enlargement]),
      (`SquareCovering.Rigidity.Detection, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Attainment, `SquareCovering.Enlargement]),
      (`SquareCovering.Rigidity.Transport, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Attainment, `SquareCovering.Enlargement, `WastedSpace]),
      (`SquareCovering.Rigidity.TransportBound, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Attainment, `SquareCovering.Enlargement, `WastedSpace]),
      -- Build the two sides of the covering profile independently.
      (`SquareCovering.Profile.Envelope, [`SquareCovering.Profile.Gap,
        `SquareCovering.Rigidity.TransportBound, `SquareCovering.Lower.Transfer,
        `SquareCovering.Comparison, `WastedSpace]),
      (`SquareCovering.Profile.Gap, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Profile.Envelope, `SquareCovering.Profile.Block,
        `SquareCovering.Comparison, `WastedSpace]),
      (`SquareCovering.Profile.Order, [`SquareCovering.Comparison, `WastedSpace]),
      -- Row selection and local multiplicity use no construction. Passing to
      -- optimal covers uses the three-range profile, independently of the
      -- optimized upper coefficient and the moving-window estimates.
      (`SquareCovering.Sharp.Sections, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Profile.Envelope, `SquareCovering.Profile.Gap, `SquareCovering.Sharp.Upper,
        `SquareCovering.Rigidity.Transport,
        `SquareCovering.Rigidity.TransportBound, `SquareCovering.Comparison, `WastedSpace]),
      (`SquareCovering.Sharp.Edges, [`SquareCovering.Construction.UpperBound,
        `SquareCovering.Profile.Envelope, `SquareCovering.Profile.Gap, `SquareCovering.Sharp.Upper,
        `SquareCovering.Comparison, `WastedSpace]),
      (`SquareCovering.Sharp.Flux, [`SquareCovering.Sharp.Upper, `SquareCovering.Profile.Order,
        `SquareCovering.Comparison, `WastedSpace]),
      (`SquareCovering.Sharp.LocalEnergy, [`SquareCovering.Sharp.Upper, `SquareCovering.Profile.Gap,
        `SquareCovering.Rigidity.TransportBound, `SquareCovering.Comparison, `WastedSpace]),
      -- Local transport and the column estimates share analytic lemmas with
      -- packing. They use neither the sharp construction nor the packing limit.
      (`SquareCovering.Sharp.Transport, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.OptimalRatio, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SharedSlope, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.CoveringPairs, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SamplePairs, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.EligibleRows, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.CommonSlope, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.ShortProfile, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.Approximations, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.OneColumn, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.FirstMoment, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SampleChoice, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SpanMoment, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.ShortField, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SectionSupport, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.VariationMeasure, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.ShortAccount, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.ReturnPrice, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SpanBound, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.TwoSpans, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.UnusedExcess, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.JointOverlap, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.CommonOverlap, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.AxisLaunch, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SixCosts, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SelectedPayment, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.TwoSpans, `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.SpanLaunch, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.LowEnergy, [`SquareCovering.Sharp.Upper, `SquareCovering.Comparison,
        `SquareCovering.Sharp.OptimalRatio, `WastedSpace.SharpWaste, `WastedSpace]),
      -- Both estimates use the same scalar minimum. The lower proof must not
      -- depend on the sharp construction or the packing comparison.
      (`SquareCovering.Sharp.ProfileLower, [`SquareCovering.Sharp.Upper,
        `SquareCovering.Sharp.Errors, `SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      (`SquareCovering.Sharp.Limits, [`SquareCovering.Comparison,
        `WastedSpace.SharpWaste, `WastedSpace]),
      -- Specializing to moving fractional parts still uses only covering estimates.
      (`SquareCovering.Sharp.Fractions, [`SquareCovering.Comparison,
        `WastedSpace.Row, `WastedSpace.Transition, `WastedSpace.BelowInteger.Relative,
        `WastedSpace.SharpWaste, `WastedSpace]),
      -- The strict-enlargement coefficient precedes the comparison with packing.
      (`SquareCovering.Sharp.Enlargement, [`SquareCovering.Comparison,
        `SquareCovering.SharpComparison, `WastedSpace.Row, `WastedSpace.Transition,
        `WastedSpace.BelowInteger.Relative, `WastedSpace.SharpWaste, `WastedSpace]),
      -- The inverse formulas use the covering laws and attainment directly.
      (`SquareCovering.Inverse.Additive, [`SquareCovering.Comparison,
        `SquareCovering.SharpComparison, `SquareCovering.Sharp.Enlargement,
        `WastedSpace.Row, `WastedSpace.Transition, `WastedSpace]),
      (`SquareCovering.Inverse.Deletions, [`SquareCovering.Comparison,
        `WastedSpace.Row, `WastedSpace.Transition, `WastedSpace]),
      -- The exponent proof is independent of the comparison with packing waste.
      (`SquareCovering.Order, [`SquareCovering.Attainment, `SquareCovering.Comparison,
        `WastedSpace, `WastedSpace.Orientations]),
      (`SquareCovering.Strict, [`SquareCovering.Attainment, `SquareCovering.Rigidity.Away,
        `SquareCovering.Rigidity.Transport, `WastedSpace]),
      (`Finite.Goebel, [`Finite.Measure, `WastedSpace]),
      (`Finite.Grid, [`Finite.HalfIntegers, `Finite.Goebel, `WastedSpace]),
      (`Finite.HalfIntegers, [`Finite.Endpoints, `Finite.Goebel, `WastedSpace]),
      (`Finite.SixDeletions, [`Finite.Grid, `Finite.HalfIntegers, `CubePacking.SixFace, `WastedSpace]),
      (`Finite.SevenDeletions, [`Finite.Grid, `Finite.HalfIntegers, `Finite.SixDeletions,
        `CubePacking.SixFace, `WastedSpace]),
      (`Finite.EightDeletions, [`Finite.NineDeletions, `CubePacking.SixFace]),
      (`Finite.NineDeletions, [`Finite.EightDeletions, `CubePacking.SixFace]),
      (`CubePacking.SixFace.Certificate, geometry),
      (`CubePacking.Dichotomy.Grid, geometry),
      (`CubePacking.SquareSections, [`CubePacking.GridCover, `CubePacking.SixFace, `CubePacking.Sixteen]),
      (`CubePacking.TwentyTwo, `CubePacking.Sixteen :: checks),
      (`CubePacking.Nineteen, `CubePacking.Sixteen :: extraSideThree),
      (`CubePacking.Seventeen, [`CubePacking.Sixteen]),
      (`Piercing.SideThree.FractionalLower, `CubePacking.SideThree.Classification :: checks),
      (`Piercing.SideThree.Twenty, [`Piercing.SideThree.FractionalLower, `CubePacking.TwentyTwo,
        `CubePacking.SideThree.Classification, `CubePacking.Sixteen]),
      (`CubePacking.Transfer, [`Deficiency, `CubePacking.SixFace]),
      (`CubePacking.SixFace, [`Deficiency, `CubePacking.Transfer, `Finite.SixDeletions,
        `Finite.SevenDeletions, `Finite.EightDeletions, `Finite.NineDeletions]),
      (`CubePacking.NineDeletions, [`CubePacking.SevenDeletions, `Finite.EightDeletions,
        `CubePacking.GridCover]),
      (`CubePacking.TenDeletions, [`Finite.NineDeletions, `CubePacking.SevenDeletions,
        `CubePacking.GridCover]),
      (`CubePacking.ElevenDeletions, [`Finite.SevenDeletions, `Finite.EightDeletions,
        `CubePacking.SevenDeletions, `CubePacking.GridCover]),
      -- The cubic lower bound uses the planar wall argument without a two-sided limit.
      (`CubePacking.Asymptotics.DeletionLower, [`Deficiency.SharpLimit,
        `CubePacking.Asymptotics.DeletionUpper, `CubePacking.Asymptotics.Staircase]),
      -- Each cubic upper bound should build with its own planar construction.
      (`CubePacking.Asymptotics.DeletionUpper, [`CubePacking.Asymptotics.Staircase]),
      (`CubePacking.Asymptotics.Staircase, [`Deficiency.Asymptotics]),
      (`HypercubePacking, [`CubePacking.SixFace, `CubePacking.Finite, `CubePacking.TwentyTwo])]
  for (entry, forbidden) in constraints ++ checks.map (·, geometry) do
    let deps ← reachable graph (`SquarePacking ++ entry)
    for dep in forbidden do
      unless graph.contains (`SquarePacking ++ dep) do
        throw <| IO.userError s!"Update the import check for {dep}"
      if deps.contains (`SquarePacking ++ dep) then
        throw <| IO.userError s!"{entry} unexpectedly depends on {dep}"
  IO.println s!"Checked {all.size} project modules."

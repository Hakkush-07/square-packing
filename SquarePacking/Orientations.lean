module

public import SquarePacking.WastedSpace.Chords
public import SquarePacking.WastedSpace.Staircase
public import SquarePacking.WastedSpace.FourAngles
public import SquarePacking.WastedSpace.ThreeAngles
public import SquarePacking.WastedSpace.Orientations
public import SquarePacking.WastedSpace.TwoOrientations
public import SquarePacking.WastedSpace.TwoOrientationLower
public import SquarePacking.WastedSpace.TwoOrientationAbove
public import SquarePacking.WastedSpace.TwoOrientationBelow
public import SquarePacking.WastedSpace.FixedOrientations.Improvement
public import SquarePacking.Finite.Diamonds

public import SquarePacking.AddingSquares
public import SquarePacking.WastedSpace.CompressionAngles
public import SquarePacking.WastedSpace.NonintegerOptima

public import SquarePacking.WastedSpace.TiltCounts
public import SquarePacking.WastedSpace.TiltScales
public import SquarePacking.WastedSpace.SharpWaste.ThreeAngles.HighTilt
public import SquarePacking.WastedSpace.SharpWaste.Typical.Intervals
public import SquarePacking.WastedSpace.SharpWaste.Gap.Observation
public import SquarePacking.WastedSpace.SharpWaste.Gap.Front
public import SquarePacking.WastedSpace.SharpWaste.Gap.StripRuns
public import SquarePacking.WastedSpace.SharpWaste.Gap.ReturnBoxes
public import SquarePacking.WastedSpace.SharpWaste.Gap.Strict
public import SquarePacking.WastedSpace.SharpWaste.Gap.Obstruction
public import SquarePacking.WastedSpace.TailProfiles

/-! # Orientations and inclinations in square packings

An orientation records the signed angle modulo a quarter turn. Inclination
measures the absolute deviation from alignment. The following results are
in `SquarePacking.WastedSpace`.

* Away from integer sides, compare `one_orientation_linear`,
  `two_orientation_two_thirds` and `orientationWaste_three_fifths`.
* `three_orientation_profile_upper` uses a common positive tilt. For each
  fixed interior fractional part, `three_orientation_comparison` bounds
  the extra waste compared with unrestricted packings.
  `SharpWaste.Gap.strict_gap` proves a strictly larger lower limiting
  coefficient for three orientations. `SharpWaste.Gap.strict_comparison`
  gives an eventual relative gap on the same boards.
  `SharpWaste.Gap.count_gain` and `SharpWaste.Gap.many_outside` give
  the gain from a fourth orientation and a lower bound on the number
  of tiles outside any three orientations, both on the waste scale.
* `four_orientation_upper` gives a leading coefficient for each fixed
  fractional part. `FourAngles.envelope` works across the whole interval.
  `four_orientation_side` gives the bound for every positive count.
* In the proof by contradiction, suppose three orientations approach
  the sharp coefficient. Then
  `three_orientation_sharp_tilts` gives the limits of all three scaled
  inclinations. See `three_orientation_high_tilt` for the maximum alone.
  `three_orientation_principal_intervals` locates the middle tilt on
  a single interval along almost every row and column.
  `SharpWaste.Gap.shared_profiles` keeps the same windows for the
  equality tests and for detecting the high inclination along paths.
  `SharpWaste.Gap.buffered_sections` selects two clear sample lines
  with little high material in much wider strips around them.
  `SharpWaste.Gap.signed_width_law` compares high lengths on shifted paths.
  `SharpWaste.Gap.principal_runs` gives two separated intervals of high
  inclination along the paths through each principal band, with the
  integral errors in `SharpWaste.Gap.RunBand.error`.
  `SharpWaste.Gap.PrincipalRuns.fields` controls physical variation in
  both directions. `SharpWaste.Gap.restart_runs` gives finite difference
  lower bounds for the long and restarted fields on those same bands.
  `FieldControl.long_local` and `FieldControl.restart_local` localize
  their variation. `SharpWaste.Gap.RunBudget.local_waste` bounds local
  waste using all four deviations and the projected low variation.
  `SharpWaste.Gap.RunBudget.small_waste` gives the relative error.
  `SharpWaste.Gap.RunBudget.observation_waste` applies the test to a
  measurable region covered by boxes. `SharpWaste.Gap.band_derivative`
  bounds the low slope on every band and `SharpWaste.Gap.strip_runs`
  bounds the full slope on thin unions along the outward span.
  `SharpWaste.Gap.CleanFrame.estimate` proves the clean rectangle
  inequality. `SharpWaste.Gap.lock_small` gives one phase per rectangle
  under summed bounds on holes, low tiles and horizontal flatness.
  `SharpWaste.Gap.return_sections` chooses interior sections and
  `SharpWaste.Gap.return_boxes` transfers the estimate to curved ends.
  `SharpWaste.Gap.sampled_sequence` gives a common mesh on a hypothetical
  sharp sequence. `MeasuredChain.variation` bounds gains and withdrawals
  on the selected span. `SharpWaste.Gap.history_sequence` controls
  raw occupation between ordinary observations on that same mesh.
  `SharpWaste.Gap.phase_band` identifies the signed high angle.
  `SharpWaste.Gap.phase_family` estimates phase errors on swept regions
  and `SharpWaste.Gap.turn_budget` bounds mean variation between leaves.
  `SharpWaste.Gap.PhaseBand.low_drift` and `SharpWaste.Gap.gap_drift`
  account for the moving endpoints. `SharpWaste.Gap.clipped_step`
  bounds one change of the clipped integral. On growth blocks,
  `SharpWaste.Gap.BandMesh.predicted_turns` bounds the phase error
  from using the running union on paths that pass the span tests.
  `SharpWaste.Gap.HistoryAvailable.phase_sample` imposes the off tests
  and thin-strip estimate on the same grid. `BandMesh.missing_drift`
  bounds phase variation across all gaps given the padded intervals.
  `SharpWaste.Gap.phase_boxes` bounds physical phase errors, including
  unstable labels. `BandMesh.physical_balance` telescopes the clipped
  integral with a given cover. `SharpWaste.Gap.transport_small` bounds
  the total transport cost at the packing scales.
  `BandMesh.grid_paths` constructs the cover on the sampled mesh.
  `BandMesh.trimmed_path` keeps each window on the original side
  and `BandMesh.trim_cost` bounds the width lost to these margins.
  `BandMesh.grid_balance` sums the changes without a cover hypothesis.
  `BandMesh.ordinary_phase` gives a combined cubic variation bound
  on surviving and returning windows in ordinary blocks, including
  signed resets and low drift. `BandMesh.swept_balance` includes
  missing strips and reduces the initial readings to the interiors of
  high intervals at resets and gaps. `SharpWaste.Gap.regular_front`
  supplies a final high interval within the advancing block.
  `SharpWaste.Gap.pair_trace_cover` converts affine traces on boxes
  to pair distances on their covered windows. `BandMesh.sampled_returns`
  constructs the rectangles at observed starts. `BandMesh.across_returns`
  transports the readings at resets after gaps to the preceding section.
  `SharpWaste.Gap.TraceGrid.return_tests` chooses the common horizontal
  labels and the waste and flatness tolerances. `BandMesh.sampled_swept`
  bounds the full swept integral. `BandMesh.end_traces` bounds the
  unclipped pair means on newly high windows in final coordinates.
  `BandMesh.end_prediction` compares predictions on the same original
  windows. `BandMesh.entry_price` bounds the error of the first-entry
  prediction. `BandMesh.fresh_width` bounds the gain before exclusions
  from below and `BandMesh.tested_width` bounds the total width after
  exclusions from above. `BandMesh.regular_blocks` retains at least
  half the reference time. `BandMesh.tested_lower` bounds the width
  of the eligible starts on these blocks from below. The two estimates
  contradict each other in `BandMesh.mesh_conflict`. Choosing the scales
  on the same boards gives `SharpWaste.Gap.no_sharp_sequence`.
* For extra tiles see `two_orientation_extra_upper` and
  `three_orientation_extra_upper`. For strict compression compare
  `CompressionAngles.three_bounds` and `CompressionAngles.four_bounds`.
* `NonintegerOptima.exact_optimum` characterizes when two orientations
  suffice for an exact optimum at large tile counts.
* `tiltedCount_tradeoff` relates the number of tilted tiles to waste.
  `Tails.formula` gives the orientation budget for several thresholds.
  `TailProfiles.criterion` characterizes attainable limiting profiles.
-/

module

public import SquarePacking.WastedSpace.SharpWaste.Spans.AllSpans
public import SquarePacking.WastedSpace.SharpWaste.Spans.PrincipalInterval

/-! # Signed returns and the directional lower bound

* `long_family` constructs a retained grid with a uniform estimate on each section.
* `launched_piece` and `grid_separation` handle a live piece with an eligible anchor.
* `board_schedule` partitions the board with a common flow in either direction.
* `direction_family` selects restarts on either axis using the quarter-turn.
* `common_scale` constructs both families with one cap and two equal nominal widths.
* `Anchors.guaranteed` accounts for all the ends and the short lifetimes.
* `Joint.samples` uses two families and the span tests to meet the budget conditions.
* `two_approximations` bounds the errors on material paths and on straight labels.
* `short_comparison` compares the restarted signal with tilt on the active strips.
* `matched_approximations` gives both estimates on the chosen scales.
* `phase_lines` selects an energetic row or column with both phase shifts.
* `SampleLine.shift_integral` accounts for both signs at unit density.
* `comparison_pairs` supplies the two path tests and the sample cap on both spans.
* `PathData.angle_difference` controls the absolute difference by the shift and waste.
* `ComparisonLine.phase_rise` includes the possible integer wraps.
* `weighted_peaks` and `partner_error` pay for the second trajectory.
* `joint_slab` sets the second flatness scale for pairs with two large angles.
* `energy_budget` integrates the weighted phase with only the jump term left to bound.
* `row_transfer` bounds endpoint errors on the original selected strips.
* `jump_budget` charges the large jumps to the same return in both signs.
* `covered_section` bounds the active comparison mass from long coverage.
* `opposite_masks` provides two disjoint tests for opposite displacements.
* `signed_return` charges both tests to the same physical measure.
* `packing_return` compares high and low points using two short line segments.
* `cap_of_low` and `peak_on_span` control the two parts of a long profile.
* `long_interval` bounds the depth of any dip between visits to a given height.
* `secant_integral` and `span_estimate` retain the sharp coefficients.
* `finite_board` combines two spans in each direction in the common budget.
* `minimum` identifies the unique scalar optimizer and `half_coefficient`
  encloses the resulting half-integer coefficient.
* `finite_energy` puts both charges in the same units with a uniform error.
* `matched_tests` supplies both spans in both directions.
* `MatchedTests.asymptotic` combines these tests with the four-orientation construction.
-/

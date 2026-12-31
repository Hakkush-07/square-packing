module

public import SquarePacking.SquareCovering.Attainment
public import SquarePacking.SquareCovering.Comparison
public import SquarePacking.SquareCovering.GridThresholds
public import SquarePacking.SquareCovering.Inverse.Additive
public import SquarePacking.SquareCovering.Inverse.Deletions
public import SquarePacking.SquareCovering.Profile.Order
public import SquarePacking.SquareCovering.Sharp.FullTrace
public import SquarePacking.SquareCovering.Sharp.LowEnergy
public import SquarePacking.SquareCovering.Sharp.SelectedPayment
public import SquarePacking.SquareCovering.Sharp.SpanLaunch
public import SquarePacking.SquareCovering.Sharp.TwoSpans

/-! # Covering a square with unit squares

In `SquarePacking.SquareCovering`, use the orientation budget `⊤` for
unrestricted covers and `3` for covers using at most three orientations.
Tiles can overlap and cross the walls. Every point of the closed target
must be covered.

* `number` is the minimum tile count and `excess` subtracts the target area.
  See `number_attained`, `area_le_number`, `number_le_grid` and `number_integer`.
* `side` is the supremal side for a prescribed count. See `side_attained`
  and `number_le_iff_le_side` for the exact inverse relation.
* `side_additive` estimates the difference between the area side and
  the largest coverable side for every count. See `sideCorrection` for
  the minimum of the two terms and `side_relative_limit` for the ratio
  at nonsquare counts above the transition scale.
* `deletion_bounds` controls the unused tile area with k² − m tiles for
  k^(3/8) ≤ m ≤ k. For smaller m, `few_deletions` and `one_deletion`
  give bounds on the shortfall from side k.
* `enlargement` is the minimum count for any strict increase of an integer
  side. See `number_right`, `enlargement_isLeast_side` and `side_eq_integer_iff`.
* `three_orientation_upper` combines the grid with two tilted bands.
  It tracks the distance to the next integer. For any budget of at least
  three, `excess_three_fifths_isBigO` gives the uniform order bound.
* `Covers.integral_density` counts overlap and overhang. The local
  orientation estimate gives `mesh_variation` and `angular_moments`.
  See `Covers.weighted_stripe` for the full-tile test and `mesh_stripe`
  for the corresponding estimate on the bounded orientation field.
* `excess_quadratic_lower` gives the preliminary inequality
  `L (⌈L⌉ - L) ≤ C (E + E²)` for every positive budget and `L ≥ 1`.
* `Rigidity.localize` reduces the stripe test to energy below a chosen
  tilt threshold. `Rigidity.regular_windows` controls squared angle
  deviations and tile counts outside an exceptional set.
* `Rigidity.WindowBounds.detect` uses the diagonal Fourier moment.
  `Rigidity.transport_estimate` transports the smoothed phases from the
  walls. Together they give `Rigidity.band_estimate` and the matching
  lower bound `excess_away_from_next_integer`.
* `extra_theta` and `half_integer` give order 3/5 for strict enlargement
  and half-integer excess, both unrestricted and with three orientations.
  See `extra_not_sqrt` for the square-root conjecture and `side_stable`
  for the corresponding plateau of the inverse count.
* `profile_theta` gives the unrestricted excess uniformly through both
  transitions below integers. See `Profile.first`, `Profile.middle`,
  `Profile.last`, `Profile.transitions` and `grid_order`. The lower bound
  `excess_gap` applies to every positive orientation budget.
* `sharp_upper` gives an unrestricted cover with leading coefficient
  `Sharp.coefficient` and a uniform error of order at most 11/20.
  `sharp_upper_relative` controls the ratio when the gap to the next
  integer times the side to the power 3/7 tends to infinity.
* `optimal_straight_energy` bounds the integral of squared tilt on most
  rows and columns as the gap times the side to the power 5/8 grows.
  See `Sharp.local_straight_energy` for errors controlled by local excess
  and `Sharp.edge_mass` for the sum along the completed tile boundaries.
* `Sharp.completed_phase_error` compares the full phase to any incident
  tile. `Sharp.active_flux` and `Sharp.transport` control the smoothed
  flow, boundary flux and phase increments using the same excess.
* `Sharp.affine_model` gives the area and horizontal trace estimates.
  `Sharp.tilt_band` and `Sharp.low_energy` control small inclinations.
  `Sharp.optimal_ratio` proves both phase ratios on straight columns
  throughout the last range of the profile.
* `Sharp.moving_window` transports a phase fit between sections.
  `Sharp.shared_slope` compares two fitted slopes and `Sharp.covering_restart`
  bounds the cost of restarting windows. `Sharp.covering_pairs` compares
  tilts on flat rows when both marginals are bounded by multiples of area.
  `Sharp.sampled_pairs` establishes those bounds for the two paths from
  a sampled column and uses one exceptional set on both spans.
* `Sharp.retained_grid` and `Sharp.select_short` select long and restarted
  windows. `Sharp.Selected.jump_cost` pays for the actual endpoint jumps.
  `Sharp.two_approximations` compares the interpolated profiles with both
  moving and straight samples. Under the explicit width and energy bounds
  `Sharp.one_column` selects one column and heights for both signs.
* `Sharp.span_launch` retains both pairs of trajectories on one sample.
  `Sharp.short_account` controls the comparison field and its signed returns.
  `Sharp.two_spans` bounds the first moment with explicit horizontal and
  vertical variation costs.
* `Sharp.common_overlap` charges the two directions to the same excess.
  `Sharp.Selected.launch` constructs the selected profiles under scalar
  tests. `Sharp.six_costs` bounds the low, high and physical short costs
  for both axes, including the restart atoms.
* `Sharp.cheap_direction` chooses the coordinate order with smaller total cost.
  `sharp_lower` gives the matching coefficient throughout the last range.
  `sharp_relative` gives the limit above the transition and `sharp_additive`
  gives the uniform formula across all real side lengths.
* `excess_le_waste` and `waste_le_excess` compare excess with packing
  waste away from integers. See also `half_integer_comparison`.
* `moving_fraction_excess_limit` gives the full coefficient for positive
  shifts tending to zero. For an interior limiting fraction, see
  `fraction_comparison` and `half_integer_asymptotics` for the shared
  leading term. `relative_comparison` takes the minimum of grid waste and
  covering excess. `inverse_square_waste` and `inverse_square_contrast`
  show how far the two problems can differ just above an integer.
* `extra_limit` and `extra_asymptotic` give the sharp coefficient for
  unrestricted strict enlargement. `grid_thresholds` compares the extra
  covering count with the extra area needed to pack one more tile.
  `extra_equivalent_area` extends the comparison to any eventually
  positive number of extra packed tiles that is little-o of k^(3/5).

The weighted covering measures for packing bounds live in `SquarePacking.Covering`.
-/

module

public import SquarePacking.WastedSpace.GridThreshold
public import SquarePacking.WastedSpace.OrientationThreshold
public import SquarePacking.WastedSpace.AboveGridWaste
public import SquarePacking.WastedSpace.Transition
public import SquarePacking.WastedSpace.Row
public import SquarePacking.Finite.UniformGap
public import SquarePacking.Finite.GridCutoffs
public import SquarePacking.Finite.Goebel.Sharp
public import SquarePacking.Finite.Goebel.HalfUnit
public import SquarePacking.Finite.TiltedRows.Envelope

/-! # Adding squares to a grid

In `SquarePacking.WastedSpace`, `first_extra_limit` gives the leading
coefficient of the side increase for one extra square. Below this
coefficient, `critical_grid_uniform` gives the exact count and waste.
For positive m = o(k), `sublinear_extra_limit` gives the same coefficient
above the area side √(k² + m), even with at most four orientations.
When m/k^(3/5) tends to b, `critical_count_limit` gives the coefficient
above k by adding b/2.
For 1 ≤ m ≤ k, `minimumSide_extra_lower` and
`minimumSide_extra_upper` show that the side increase for k² + m tiles has
order k^(-2/5) + m/k. The construction in `three_orientation_extra_upper`
uses at most three orientations.

Across the whole row, `uniform_side_limits` gives the sharp additive
correction to the area bound. The first jump is eventually the unique
largest one by `first_jump_largest`. For linear additions,
`linear_addition_limit` and `starting_grid_limit` give the two coefficients.

* `above_grid_waste` describes waste at side k + r for large k and 0 ≤ r ≤ 1/2.
* `uniform_gap` measures the excess over the area bound and its tangent.
* `GridCutoffs.cutoff_bounds` compares choosing one tilt for all large grids
  with choosing orientations separately for each grid.
* `GridCutoffs.stacksFrom_lower` gives the matching leading coefficient
  for two parallel-stack bands, even with irregular spacing.
* `SquarePacking.Goebel.Bands.fixed_fraction_eventually` bounds the leading
  coefficient of two-orientation waste at a fixed fractional part.

`SquarePacking.Goebel.one_extra_from_42` extends a given packing at k = 42.
`SquarePacking.Goebel.HalfUnit.side_half_from_1948` uses finite strip certificates
to extend the strict half-unit bound above the area side down to 1,948 tiles.
`SquarePacking.TiltedRows.closed_bound` gives a count below side k + 3/5
assuming the arithmetic estimate `SquarePacking.TiltedRows.WidthCheck`.
-/

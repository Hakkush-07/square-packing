module

public import SquarePacking.WastedSpace.GridThreshold
public import SquarePacking.WastedSpace.OrientationThreshold
public import SquarePacking.WastedSpace.AboveGridWaste
public import SquarePacking.Finite.UniformGap
public import SquarePacking.Finite.GridCutoffs
public import SquarePacking.Finite.Goebel.Sharp
public import SquarePacking.Finite.TiltedRows.Envelope

/-! # Adding squares to a grid

In `SquarePacking.WastedSpace`, `grid_plateau_two_fifths` gives an interval
where the grid stays optimal. For 1 ≤ m ≤ k, `minimumSide_extra_lower` and
`minimumSide_extra_upper` show that the side increase for k² + m tiles has
order k^(-2/5) + m/k. The construction in `three_orientation_extra_upper`
uses at most three orientations.

* `above_grid_waste` describes waste at side k + r for large k and 0 ≤ r ≤ 1/2.
* `uniform_gap` measures the excess over the area bound and its tangent.
* `GridCutoffs.cutoff_bounds` compares choosing one tilt for all large grids
  with choosing orientations separately for each grid.

`SquarePacking.Goebel.one_extra_from_42` extends a given packing at k = 42.
`SquarePacking.TiltedRows.closed_bound` gives a count below side k + 3/5
assuming the arithmetic estimate `SquarePacking.TiltedRows.WidthCheck`.
-/

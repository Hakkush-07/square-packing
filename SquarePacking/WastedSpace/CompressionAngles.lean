module

public import SquarePacking.WastedSpace.CompressionAngles.Three
public import SquarePacking.WastedSpace.CompressionAngles.Explicit
public import SquarePacking.WastedSpace.CompressionAngles.Interval

/-! # Orientations in strictly compressed square packings

`CompressionAngles.three_bounds` and `four_bounds` give the deletion orders
k^(2/5) and k^(3/8). The former lower bound allows both signs of each of
three inclinations. The latter holds without an orientation restriction.
`three_explicit` gives a numerical bound on every positive grid and
`three_explicit_large` bounds the two positive tangents for k ≥ 12⁵.

`populations` counts four disjoint inclination ranges. `outside_bounds` and
`four_witness` give matching bounds for the number of tiles outside a list
of one, two or three inclinations. One packing realizes all three upper bounds.

`interval` separates the optimal sides for three and four orientations.
`optimal_inclinations` applies to every unrestricted optimum in that range.
-/

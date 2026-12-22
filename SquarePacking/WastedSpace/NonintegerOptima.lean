module

public import SquarePacking.WastedSpace.NonintegerOptima.Exceptions
public import SquarePacking.WastedSpace.NonintegerOptima.Savings

/-! # Orientations at large noninteger optima

At side k-r, `NonintegerOptima.three_upper` gives a construction uniform
down to arbitrarily small positive r. The comparison with two orientations
allows both a smaller container and more tiles (`improvement`).

For all sufficiently large counts, `exact_optimum` characterizes equality
of the two-orientation and unrestricted minimum sides. At noninteger optima
`exceptions` counts tiles outside every pair of absolute inclinations.
The side savings in `savings` use the fractional part of the restricted side.
-/

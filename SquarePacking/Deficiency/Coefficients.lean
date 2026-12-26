module

public import SquarePacking.Deficiency.Coefficients.Join
public import SquarePacking.Deficiency.Coefficients.Limits
public import SquarePacking.Deficiency.Coefficients.Blocks
public import SquarePacking.Deficiency.Coefficients.Paths
public import SquarePacking.Deficiency.Coefficients.Charging
public import SquarePacking.Deficiency.Coefficients.Budget
public import SquarePacking.Deficiency.Coefficients.Middle

/-! # Normalized grid deficiency and coefficient estimates

Let D(k) be the fewest deletions that permit compression of a k × k grid.
In `SquarePacking.Deficiency.Coefficients`, `join` makes D + 1 subadditive
on positive integers. Given an eventual upper bound, `limit_points` proves
that the limit points of `normalized`, the sequence D(k)/k^(3/8), fill the
closed interval from its liminf to its limsup. Import
`SquarePacking.Deficiency.Asymptotics` for `normalized_deficiency_limit_points`,
which supplies the bound from the four-orientation construction.

* `Blocks.minimum` optimizes the leading coefficient for signed tilted blocks.
* `Paths.closed_path` deduces the path inequality from a finite certificate.
* `coefficient` and `Middle.improved` give coefficient bounds under the wall
  hypotheses `Walls` and `Middle.JointWalls`, respectively.
-/

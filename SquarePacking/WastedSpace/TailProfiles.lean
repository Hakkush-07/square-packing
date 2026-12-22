module

public import SquarePacking.WastedSpace.TailProfiles.Criterion
public import SquarePacking.WastedSpace.TailProfiles.Examples

/-! # Which tilt thresholds can be sharp together?

The criterion characterizes attainable lower limits by square-root
summability. The construction in `realize` gives ordinary limits, including
at zero coefficients, with an arbitrarily slowly growing orientation cap.
The theorem `extra` prescribes the tile count above a grid.

For the converse, `diagonal` bounds a band using the product of its
projected size and the variation of the saturated secant. Both costs sum
over separated scales. Theorems `tail_bound` and `necessary` pass from
bands to tails and then to lower limits.
-/

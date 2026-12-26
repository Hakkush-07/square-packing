module

public import SquarePacking.WastedSpace.Chords
public import SquarePacking.WastedSpace.Staircase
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
public import SquarePacking.WastedSpace.TailProfiles

/-! # Orientations and inclinations in square packings

An orientation records the signed angle modulo a quarter turn. Inclination
measures the absolute deviation from alignment. The following results are
in `SquarePacking.WastedSpace`.

* Away from integer sides, compare `one_orientation_linear`,
  `two_orientation_two_thirds` and `orientationWaste_three_fifths`.
* For extra tiles see `two_orientation_extra_upper` and
  `three_orientation_extra_upper`. For strict compression compare
  `CompressionAngles.three_bounds` and `CompressionAngles.four_bounds`.
* `NonintegerOptima.exact_optimum` characterizes when two orientations
  suffice for an exact optimum at large tile counts.
* `tiltedCount_tradeoff` relates the number of tilted tiles to waste.
  `Tails.formula` gives the orientation budget for several thresholds.
  `TailProfiles.criterion` characterizes attainable limiting profiles.
-/

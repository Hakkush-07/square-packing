module

public import SquarePacking.CubePacking.Asymptotics.CommonAxis
public import SquarePacking.CubePacking.Asymptotics.DeletionLower
public import SquarePacking.CubePacking.Asymptotics.DeletionUpper
public import SquarePacking.CubePacking.Asymptotics.Exterior
public import SquarePacking.CubePacking.Asymptotics.FaceConservation
public import SquarePacking.CubePacking.Asymptotics.LocalAngularLimit
public import SquarePacking.CubePacking.Asymptotics.MixedSliceGeometry
public import SquarePacking.CubePacking.Asymptotics.PhaseBound
public import SquarePacking.CubePacking.Asymptotics.SelectedChords
public import SquarePacking.CubePacking.Asymptotics.TilePhase
public import SquarePacking.CubePacking.Asymptotics.Staircase
public import SquarePacking.CubePacking.Asymptotics.TwoFrameContacts
public import SquarePacking.CubePacking.Asymptotics.WindowCriterion
public import SquarePacking.CubePacking.CubicWaste

/-! # Cubic wasted volume, local face-normal conservation, exterior phase, and deletion estimates

`DeletionLower` transfers the planar lower limit with factor 39/28 using the one-plane replay.
In `SquarePacking.HypercubePacking`, two independent applications of the
shell recurrence give upper bounds for the cubic deletion threshold.

* `DeletionUpper` proves `cStar_three_eleven_eighths` using the planar four-orientation bound.
* `Staircase` proves `cStar_three_seven_fifths` using the planar staircase.
-/

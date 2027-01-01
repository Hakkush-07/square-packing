module

-- Square packing
public import SquarePacking.WastedSpace
public import SquarePacking.WastedSpace.BelowInteger
public import SquarePacking.WastedSpace.BelowInteger.Deletions
public import SquarePacking.WastedSpace.TwoSided
public import SquarePacking.WastedSpace.Transition
public import SquarePacking.WastedSpace.Row
public import SquarePacking.Deficiency
public import SquarePacking.Deficiency.Asymptotics
public import SquarePacking.Deficiency.Rectangle
public import SquarePacking.Deficiency.Rectangle.Daniel
public import SquarePacking.Deficiency.Rectangle.Estimates
public import SquarePacking.Deficiency.Rectangle.Ratio
public import SquarePacking.Deficiency.Rectangle.Uniform
public import SquarePacking.Deficiency.Coefficients
public import SquarePacking.Deficiency.Effective.Bound
public import SquarePacking.Deficiency.SharpLimit
public import SquarePacking.Deficiency.Steps.Envelope
public import SquarePacking.Deficiency.Thresholds
public import SquarePacking.AddingSquares
public import SquarePacking.Orientations
public import SquarePacking.Covering
public import SquarePacking.Finite
public import SquarePacking.StripMeasure

-- Covering a square with unit squares
public import SquarePacking.SquareCovering

-- Cubes and hypercubes
public import SquarePacking.CubePacking
public import SquarePacking.CubePacking.Asymptotics
public import SquarePacking.CubePacking.Finite
public import SquarePacking.HypercubePacking
public import SquarePacking.HypercubePacking.CommonBall
public import SquarePacking.HypercubePacking.DimensionLimit
public import SquarePacking.HypercubePacking.Seven

-- Unavoidable sets and piercing
public import SquarePacking.Piercing

-- Centered maximal inequality for squares
public import SquarePacking.HardyLittlewood

-- Fourier detector estimates
public import SquarePacking.Fourier.IntegerUpperBound
public import SquarePacking.Fourier.RealDetectorLower

/-! # Square packing

Import `SquarePacking` for the full library or choose a topic above.
For example, `SquarePacking.AddingSquares` brings together the lower and
upper bounds on the side needed for extra tiles. Individual proofs can
import the narrower modules listed in each topic file.
-/

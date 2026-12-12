module

public import SquarePacking.CubePacking.Sections.CapFormula

/-! # Rational cap and section tests for the six-face certificates

The checker evaluates these tests at the endpoints of orientation boxes.
`WallTest` proves their geometric meaning.
-/

@[expose] public section

namespace SquarePacking.CubePacking.SixFace

/-- The two local estimates use the same extraction height and different cap depths. -/
inductive Cut where
  | halfStrip | onePlane
  deriving DecidableEq

namespace Cut

def depth : Cut → Rat
  | .halfStrip => 1 / 2
  | .onePlane => 17 / 20

def areaWeight : Cut → Rat
  | .halfStrip => 3 / 31
  | .onePlane => 27 / 70

def automaticHeight : Cut → Rat
  | .halfStrip => 1 / 2
  | .onePlane => 13 / 28

end Cut

/-- Rational lower and upper bounds for the three nonnegative direction cosines. -/
structure Bounds where
  aLo : Rat
  aHi : Rat
  bLo : Rat
  bHi : Rat
  cLo : Rat
  cHi : Rat

namespace Bounds

def capUpper (B : Bounds) (u : Rat) : Rat := UniformCap.formula [B.aLo, B.bLo, B.cLo] 0 u

def areaLower (B : Bounds) (u : Rat) : Rat := max 0 ((1 -
  UniformCap.formula [B.bLo, B.cLo] 0 (B.bHi + B.cHi - u) -
  UniformCap.formula [B.bLo, B.cLo] 0 (u - B.aLo)) / B.aHi)

/-- An arithmetic test of the bad branch at the stated bottom height. -/
def capTest (B : Bounds) (mode : Cut) (m : Rat) : Bool :=
  decide (B.capUpper (mode.depth - m) ≤ mode.areaWeight * B.areaLower (17 / 20 - m))

def score (B : Bounds) (mode : Cut) (m : Rat) : Bool :=
  decide (mode.automaticHeight ≤ m) || B.capTest mode m

def withCapacity (B : Bounds) (mode : Cut) (K : Rat) : Bool :=
  decide (max 0 (2 * (17 / 20) - (B.aLo + B.bLo + B.cLo)) ≤ K) &&
    B.score mode (max 0 (17 / 20 - (B.aHi + B.bHi + B.cHi) / 2 + K / 2))

end Bounds
end SquarePacking.CubePacking.SixFace

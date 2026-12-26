module

public import SquarePacking.CubePacking.Asymptotics.ShellBounds
public import SquarePacking.Deficiency.Asymptotics

/-! # Cubic deficiency from four-orientation square packings

Each new shell costs at most three planar deficiencies and three edge tiles.
Summing the planar bound of order k^(3/8) gives the exponent 1 + 3/8 = 11/8.
-/

@[expose] public section
noncomputable section

open Filter Asymptotics

namespace SquarePacking.HypercubePacking

/-- The cubic deletion threshold is O(k^(11/8)). -/
theorem cStar_three_eleven_eighths :
    (fun k : ℕ => (cStar 3 k : ℝ)) =O[atTop] (fun k => (k : ℝ) ^ (11 / 8 : ℝ)) :=
  cStar_three_eleven_eighths_of_planar Deficiency.cStar_three_eighths_theta.isBigO

end SquarePacking.HypercubePacking

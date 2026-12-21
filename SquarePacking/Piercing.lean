module

public import SquarePacking.Piercing.Center
public import SquarePacking.Piercing.Density
public import SquarePacking.Piercing.Eleven
public import SquarePacking.Piercing.Planar.Disk.Annuli
public import SquarePacking.Piercing.SideThree
public import SquarePacking.Piercing.Steps

/-! # Piercing and unavoidable sets

* `Numbers` and `Transfer` cover finite sets, interior hits and products.
* `Fractional` treats arbitrary finite Borel measures. `Fractional.Averaging`
  gives the dual lower bound from moving test tiles. `Fractional.Continuity`
  proves left continuity above the unit tile diameter.
* `Density` gives the common limit and the periodic characterization.
* `Planar` proves the sharp density 2/√3 and the uniqueness of the unit
  triangular lattice among periodic minimizers.
* `Eleven` gives the exact jump from eight to eleven in dimension three.
* `Steps` treats the grid intervals and the larger lower bounds beyond them.
* `Center` and `SideThree` give further finite-dimensional applications.

The dimension-seven application in `Center` takes external cover hypotheses.
-/

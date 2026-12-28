module

public import SquarePacking.Covering.Comparison
public import SquarePacking.Covering.Sparse
public import SquarePacking.Covering.Sparse.Localization
public import SquarePacking.Covering.Restricted.Strips
public import SquarePacking.Covering.Restricted.Selectors
public import SquarePacking.Covering.Wall

/-! # Covering measures and finite fractional packings

* `Covering.duality` identifies the two values for any set of orientations.
* `Covering.saving_le_deficiency` relates the unrestricted value to strict compression.
* `Covering.finite_list` and `Covering.fixed_list` give quantitative obstructions
  to bounded savings with a common list of orientations.
* `Covering.upright_budget` and `Covering.Sparse.zero_iff` settle the zero-tilt case.
* `Covering.Sparse.integer_order` and `Covering.Sparse.real_order` prove the matching
  order given the weighted estimates for finite lists, `Covering.Sparse.Estimates`.
* `Covering.Sparse.persistent` localizes integer-line mass given weighted line estimates.
* `Covering.Restricted.offset_order` gives the order at each offset below an integer.
  The strip example and the short-board counterexample are unconditional.
* `Covering.Directional.reduction` bounds the cost of approximate point selectors.
* `Covering.Wall.at_depth` gives the depth, load and loss of a dyadic wall.
* `Covering.bounded_of_bands` isolates the weighted estimates required for
  the upper bound. Its hypothesis `Covering.BandEstimates` is proved in the paper.
* `Covering.saving_ratio` compares any uniform ceiling with the deletion threshold.
-/

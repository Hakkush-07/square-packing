module

public import SquarePacking.WastedSpace.SharpWaste.Charging.Limit
public import SquarePacking.WastedSpace.SharpWaste.Charging.Physical
public import SquarePacking.WastedSpace.SharpWaste.Charging.Weights

/-! # Charging both directions to one waste budget

* `Tube.prepare` chooses the slabs and working ends from anchor and swept costs.
* `supply` and `assigned_family` turn the staggered rows into distinct contact gaps.
* `finite_charge` prices those gaps and the remaining long-contact jumps together.
* `smooth_price` controls the derivative off the slabs, including motion of the wall.
* `common_charge` gives the finite constant-test estimate for all working intervals.
* `six_terms` splits long profiles and includes physical widths and restart jumps.
* `moving_measure` realizes the comparison cost on physical sections of the board.
* `launch_weight` supplies section weights of nearly full mass.
* `stage` chooses the tolerances before the packing and adjusts the working ends.
* `six_limit` gives the limiting inequality for selected families with bounded
  normalized waste. It does not make the subsequent choice of test sections.
-/
